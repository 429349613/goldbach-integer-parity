import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Goal A Exact Parity-Localization & Goal B Exact `SP-33` Exhaustion

Author: `nap`

Contents:
1. Goal A exact pointwise Liouville parity identity `[Z, Z]_R^adv = [Z, Z]_R^true - [U, U]_R^true`
   and all 4 global budget identities (`[U, U]^adv`, `[P, U]^adv`, `[P, P]^adv`, `[Z, Z]^adv`),
   both for arbitrary sign functions `μs` with `μs m ^ 2 = 1_{Squarefree m}` and specialized to
   `ArithmeticFunction.moebius`.
2. Goal A exact local Euler factor identity `L_p(0, 0) / (1 - 1/p)^2` for all primes `p`
   (`¬ p ∣ X`, `p ∣ X ∧ ¬ p^2 ∣ X`, `p^2 ∣ X`), plus `g(2) = 0` for `2 ∥ X`, `g(2) = 1/3` for
   `4 ∣ X`, and `g(p) ≥ 0` (division-free zero-frequency positivity).
3. Goal B exact `SP-33` exhaustion theorem `Ω_full = Ω_cov` (both half `u ≤ v` and full
   symmetrized `u ↔ v`), strict inclusion `Ω_old ⊊ Ω_full`, exact boundary limits (diagonal
   `7/16` vs `4/9`, wing `1/3` vs `3/8`), and exact rational polygon areas (`1/144`, `107/10764`,
   `293/28704`, `29/3036`, `7/1248`) proved via exact shoelace formula AND pointwise region
   decomposition into triangles.
4. All 4 Lichtman (2023) `thm:DI12` inequalities (`θ_KS = 7/32`) proved monotonically across
   `Ω_sym` with exact worst-case margin `≥ 1/32` at `(7/16, 7/16)`, exact margins at all 4
   vertices, and exact `DI12` wall `u + v = 167/192` (`167/384 < 7/16`).
5. Exact 5-branch (`Theorem B.1`) and 4-branch (`Theorem B.2`) descending-greedy exponent
   inequalities, full natural-number case-split coverage theorems, and automatic `Nat.Coprime a b`
   from `P^+(a) < P^-(b / S(b))`.
6. Exact `SP-33` brick-wall witnesses for 3-prime (`u = v = 7/16`, `W_λ = +5`, `F_λ = -6`) and
   2-prime (`(1/3, 1/2)`, `W_λ = +3`, `F_λ = -2`), both for general distinct primes and specialized
   to `101 * 103 * 107` and `101 * 103`.
-/

namespace NapIntegerParity

open scoped BigOperators
open ArithmeticFunction

/-! ## Section 1: Goal A Exact Pointwise Parity Identity -/

/-- The Liouville parity adversary weight `w_adv(m, n) = 1 - μs(m) * μs(n)`. -/
def advWeight (μs : ℕ → ℝ) (m n : ℕ) : ℝ :=
  1 - μs m * μs n

/-- Inner bilinear divisor sum restricted by selector `R`. -/
def innerSelSum (R : ℕ → ℕ → Prop) [DecidableRel R] (w : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ e ∈ m.divisors, ∑ j ∈ n.divisors, if R e j then w e j else 0

/-- `[U, U]_R^true` for arbitrary `μs`, region `I`, selector `R`, and weight `w`. -/
def uuTrue (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, μs m ^ 2 * μs (X - m) ^ 2 * innerSelSum R w m (X - m)

/-- `[Z, Z]_R^true` for arbitrary `μs`, region `I`, selector `R`, and weight `w`. -/
def zzTrue (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, (μs m * μs (X - m)) * innerSelSum R w m (X - m)

/-- `[Z, Z]_R^adv` weighted by `1 - μs(m) * μs(X - m)`. -/
def zzAdv (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, advWeight μs m (X - m) * (μs m * μs (X - m)) * innerSelSum R w m (X - m)

/-- `[U, U]_R^adv` weighted by `1 - μs(m) * μs(X - m)`. -/
def uuAdv (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, advWeight μs m (X - m) * (μs m ^ 2 * μs (X - m) ^ 2) * innerSelSum R w m (X - m)

/-- `[P, U]_R^true` where `P = U - Z` carries factor `μs(m)^2 - μs(m)`. -/
def puTrue (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, (μs m ^ 2 - μs m) * μs (X - m) ^ 2 * innerSelSum R w m (X - m)

/-- `[P, P]_R^true` where `P = U - Z` carries factor `(μs(m)^2 - μs(m)) * (μs(n)^2 - μs(n))`. -/
def ppTrue (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, (μs m ^ 2 - μs m) * (μs (X - m) ^ 2 - μs (X - m)) * innerSelSum R w m (X - m)

/-- `[P, U]_R^adv` weighted by `1 - μs(m) * μs(X - m)`. -/
def puAdv (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, advWeight μs m (X - m) * ((μs m ^ 2 - μs m) * μs (X - m) ^ 2) *
    innerSelSum R w m (X - m)

/-- `[P, P]_R^adv` weighted by `1 - μs(m) * μs(X - m)`. -/
def ppAdv (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, advWeight μs m (X - m) * ((μs m ^ 2 - μs m) * (μs (X - m) ^ 2 - μs (X - m))) *
    innerSelSum R w m (X - m)

private lemma sq_eq_zero_or_one_of_sqfree {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0) (m : ℕ) :
    μs m = 0 ∨ μs m = 1 ∨ μs m = -1 := by
  have h := hμ m
  split_ifs at h with hs
  · have hmul : (μs m - 1) * (μs m + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (by nlinarith)

private lemma cube_eq_self_of_sqfree {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0) (m : ℕ) :
    μs m ^ 3 = μs m := by
  rcases sq_eq_zero_or_one_of_sqfree hμ m with h | h | h <;> rw [h] <;> norm_num

/-- Real-valued Möbius square equals the squarefree indicator. -/
theorem moebius_sq_real (m : ℕ) :
    ((ArithmeticFunction.moebius m : ℝ) ^ 2) = if Squarefree m then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (ArithmeticFunction.moebius_sq (n := m))
  push_cast at h
  split_ifs at h ⊢ <;> simpa using h

/-- Non-negativity of the Liouville parity adversary weight `1 - μs(m) * μs(n)`. -/
theorem advWeight_nonneg {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0) (m n : ℕ) :
    0 ≤ advWeight μs m n := by
  unfold advWeight
  rcases sq_eq_zero_or_one_of_sqfree hμ m with hm | hm | hm <;>
    rcases sq_eq_zero_or_one_of_sqfree hμ n with hn | hn | hn <;>
    rw [hm, hn] <;> norm_num

/-- The Liouville parity adversary weight vanishes identically on prime pairs. -/
theorem advWeight_moebius_prime_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    advWeight (fun n => (ArithmeticFunction.moebius n : ℝ)) p q = 0 := by
  unfold advWeight
  dsimp only []
  rw [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

/-- Goal A exact pointwise parity-localization identity:
`[Z, Z]_R^adv = [Z, Z]_R^true - [U, U]_R^true` for arbitrary `X, I, R, w, μs`. -/
theorem zz_adv_eq_zz_sub_uu (μs : ℕ → ℝ) (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (w : ℕ → ℕ → ℝ) :
    zzAdv μs X I R w = zzTrue μs X I R w - uuTrue μs X I R w := by
  unfold zzAdv zzTrue uuTrue advWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Global budget identity 1: `[U, U]_R^adv = [U, U]_R^true - [Z, Z]_R^true`. -/
theorem uu_adv_eq_uu_sub_zz {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0)
    (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (w : ℕ → ℕ → ℝ) :
    uuAdv μs X I R w = uuTrue μs X I R w - zzTrue μs X I R w := by
  unfold uuAdv uuTrue zzTrue advWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := cube_eq_self_of_sqfree hμ m
  have h2 := cube_eq_self_of_sqfree hμ (X - m)
  calc
    (1 - μs m * μs (X - m)) * (μs m ^ 2 * μs (X - m) ^ 2) * innerSelSum R w m (X - m)
        = (μs m ^ 2 * μs (X - m) ^ 2 - μs m ^ 3 * μs (X - m) ^ 3) * innerSelSum R w m (X - m) := by
            ring
    _ = (μs m ^ 2 * μs (X - m) ^ 2 - μs m * μs (X - m)) * innerSelSum R w m (X - m) := by
          rw [h1, h2]
    _ = μs m ^ 2 * μs (X - m) ^ 2 * innerSelSum R w m (X - m) -
          μs m * μs (X - m) * innerSelSum R w m (X - m) := by ring

/-- Global budget identity 2: `[P, U]_R^adv = 2 * [P, U]_R^true - [P, P]_R^true`. -/
theorem pu_adv_eq_two_pu_sub_pp {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0)
    (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (w : ℕ → ℕ → ℝ) :
    puAdv μs X I R w = 2 * puTrue μs X I R w - ppTrue μs X I R w := by
  unfold puAdv puTrue ppTrue advWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := cube_eq_self_of_sqfree hμ m
  have h2 := cube_eq_self_of_sqfree hμ (X - m)
  rcases sq_eq_zero_or_one_of_sqfree hμ m with hm | hm | hm <;>
    rcases sq_eq_zero_or_one_of_sqfree hμ (X - m) with hn | hn | hn <;>
    simp only [hm, hn] at h1 h2 ⊢ <;> ring

/-- Global budget identity 3: `[P, P]_R^adv = 0`. -/
theorem pp_adv_eq_zero {μs : ℕ → ℝ}
    (hμ : ∀ m, μs m ^ 2 = if Squarefree m then 1 else 0)
    (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (w : ℕ → ℕ → ℝ) :
    ppAdv μs X I R w = 0 := by
  unfold ppAdv advWeight
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases sq_eq_zero_or_one_of_sqfree hμ m with hm | hm | hm <;>
    rcases sq_eq_zero_or_one_of_sqfree hμ (X - m) with hn | hn | hn <;>
    simp [hm, hn]

/-- Global budget identity 4 (Möbius specialization bundle): all 4 budget identities simultaneously. -/
theorem global_parity_budget_moebius (X : ℕ) (I : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (w : ℕ → ℕ → ℝ) :
    let μs : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ)
    uuAdv μs X I R w = uuTrue μs X I R w - zzTrue μs X I R w ∧
    puAdv μs X I R w = 2 * puTrue μs X I R w - ppTrue μs X I R w ∧
    ppAdv μs X I R w = 0 ∧
    zzAdv μs X I R w = zzTrue μs X I R w - uuTrue μs X I R w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact uu_adv_eq_uu_sub_zz moebius_sq_real X I R w
  · exact pu_adv_eq_two_pu_sub_pp moebius_sq_real X I R w
  · exact pp_adv_eq_zero moebius_sq_real X I R w
  · exact zz_adv_eq_zz_sub_uu _ X I R w

/-! ## Section 2: Goal A Exact Local Euler Factor Identity -/

/-- Local squarefree-pair constant `B_X(p) = 1 - (2 - 1_{p^2 | X}) / p^2`. -/
def localBX (X p : ℕ) : ℚ :=
  1 - (2 - if p ^ 2 ∣ X then (1 : ℚ) else 0) / (p : ℚ) ^ 2

/-- Local cofactor weight `g(p) = (p - 1 - 1_{p || X}) / (p^2 - 2 + 1_{p^2 | X})`. -/
def localG (X p : ℕ) : ℚ :=
  ((p : ℚ) - 1 - if p ∣ X ∧ ¬ p ^ 2 ∣ X then (1 : ℚ) else 0) /
    ((p : ℚ) ^ 2 - 2 + if p ^ 2 ∣ X then (1 : ℚ) else 0)

/-- Local Euler factor evaluated at `s = t = 0`: `L_p(0, 0)`. -/
def localL00 (X p : ℕ) : ℚ :=
  localBX X p * (1 - 2 * localG X p + (if p ∣ X then (1 : ℚ) else 0) * localG X p)

private lemma prime_rat_ge_two {p : ℕ} (hp : p.Prime) : (2 : ℚ) ≤ (p : ℚ) := by
  exact_mod_cast hp.two_le

/-- Non-negativity of `localG X p` for every prime `p` (so `1 + localG X p ≥ 1 > 0`). -/
theorem localG_nonneg (X : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ localG X p := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := prime_rat_ge_two hp
  unfold localG
  split_ifs <;> apply div_nonneg <;> nlinarith

/-- For `2 ∥ X`, `localG X 2 = 0`. -/
theorem localG_two_exact_dvd {X : ℕ} (h2 : 2 ∣ X) (h4 : ¬ 4 ∣ X) : localG X 2 = 0 := by
  unfold localG
  have h2sq : ¬ (2 : ℕ) ^ 2 ∣ X := by simpa using h4
  simp only [h2, h2sq, not_false_eq_true, and_self, ↓reduceIte]
  norm_num

/-- For `4 ∣ X`, `localG X 2 = 1 / 3`. -/
theorem localG_two_four_dvd {X : ℕ} (h4 : 4 ∣ X) : localG X 2 = 1 / 3 := by
  have h2 : 2 ∣ X := dvd_trans (by norm_num : 2 ∣ 4) h4
  have h2sq : (2 : ℕ) ^ 2 ∣ X := by simpa using h4
  unfold localG
  simp only [h2, h2sq, not_true_eq_false, and_false, ↓reduceIte]
  norm_num

/-- Local Euler factor identity when `p ∤ X`: `L_p(0,0) / (1 - 1/p)^2 = 1 - 1/(p-1)^2`. -/
theorem localL00_div_sq_not_dvd (X : ℕ) {p : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ X) :
    localL00 X p / (1 - 1 / (p : ℚ)) ^ 2 = 1 - 1 / ((p : ℚ) - 1) ^ 2 := by
  have hsq : ¬ p ^ 2 ∣ X := fun h => hdvd (dvd_trans (dvd_pow_self p (by norm_num)) h)
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := prime_rat_ge_two hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hden : (p : ℚ) ^ 2 - 2 ≠ 0 := by nlinarith
  unfold localL00 localBX localG
  simp only [hdvd, hsq, false_and, ↓reduceIte, sub_zero, add_zero, zero_mul]
  field_simp [hp0, hpm1, hden]
  ring

/-- Local Euler factor identity when `p ∥ X`: `L_p(0,0) / (1 - 1/p)^2 = p / (p - 1)`. -/
theorem localL00_div_sq_exact_dvd (X : ℕ) {p : ℕ} (hp : p.Prime)
    (hexact : p ∣ X ∧ ¬ p ^ 2 ∣ X) :
    localL00 X p / (1 - 1 / (p : ℚ)) ^ 2 = (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := prime_rat_ge_two hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hden : (p : ℚ) ^ 2 - 2 ≠ 0 := by nlinarith
  unfold localL00 localBX localG
  simp only [hexact.1, hexact.2, and_self, not_false_eq_true, ↓reduceIte, sub_zero, add_zero, one_mul]
  field_simp [hp0, hpm1, hden]
  ring

/-- Local Euler factor identity when `p^2 ∣ X`: `L_p(0,0) / (1 - 1/p)^2 = p / (p - 1)`. -/
theorem localL00_div_sq_sq_dvd (X : ℕ) {p : ℕ} (hp : p.Prime) (hsq : p ^ 2 ∣ X) :
    localL00 X p / (1 - 1 / (p : ℚ)) ^ 2 = (p : ℚ) / ((p : ℚ) - 1) := by
  have hdvd : p ∣ X := dvd_trans (dvd_pow_self p (by norm_num)) hsq
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := prime_rat_ge_two hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hden : (p : ℚ) ^ 2 - 2 + 1 ≠ 0 := by nlinarith
  unfold localL00 localBX localG
  simp only [hdvd, hsq, not_true_eq_false, and_false, ↓reduceIte, sub_zero, one_mul]
  field_simp [hp0, hpm1, hden]
  ring

/-- Unified local Euler factor identity whenever `p ∣ X`. -/
theorem localL00_div_sq_dvd (X : ℕ) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ X) :
    localL00 X p / (1 - 1 / (p : ℚ)) ^ 2 = (p : ℚ) / ((p : ℚ) - 1) := by
  by_cases hsq : p ^ 2 ∣ X
  · exact localL00_div_sq_sq_dvd X hp hsq
  · exact localL00_div_sq_exact_dvd X hp ⟨hdvd, hsq⟩

/-! ## Section 3: Goal B Exact `SP-33` Exhaustion Theorem & Exact Polygon Areas -/

/-- `SP-33` lower exponent `b_-(u, v) = 3/2 - 2u - v`. -/
def bMinus (u v : ℚ) : ℚ := 3 / 2 - 2 * u - v

/-- `SP-33` upper exponent `b_+(v) = 3v - 1`. -/
def bPlus (v : ℚ) : ℚ := 3 * v - 1

/-- Half-square `SV-58` region `Ω_old ∩ {u ≤ v}`. -/
def OmegaOldHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧ 4 * u + 5 * v > 4

/-- Half-square elementary wing region `Ω_wing ∩ {u ≤ v}`. -/
def OmegaWingHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧ 3 * u + 2 * v > 2 ∧ 2 * u + 9 * v > 5

/-- Half-square central symmetric kite `Ω_sym ∩ {u ≤ v}`. -/
def OmegaSymHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧ 6 * u + v > 3 ∧ 10 * u + 6 * v > 7

/-- Half-square full region `Ω_full ∩ {u ≤ v}`. -/
def OmegaFullHalf (u v : ℚ) : Prop :=
  OmegaWingHalf u v ∨ OmegaSymHalf u v

/-- Half-square single-sided `SP-33` ceiling `Ω_cov ∩ {u ≤ v}`. -/
def OmegaCovHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧ 3 * u + 2 * v > 2 ∧ u + 6 * v > 3 ∧
    (10 * u + 6 * v > 7 ∨ 2 * u + 9 * v > 5)

/-- Full symmetrized `SV-58` region `Ω_old`. -/
def OmegaOld (u v : ℚ) : Prop :=
  0 < u ∧ u < 1 / 2 ∧ 0 < v ∧ v < 1 / 2 ∧ 4 * min u v + 5 * max u v > 4

/-- Full symmetrized elementary wing region `Ω_wing`. -/
def OmegaWing (u v : ℚ) : Prop :=
  0 < u ∧ u < 1 / 2 ∧ 0 < v ∧ v < 1 / 2 ∧
    3 * min u v + 2 * max u v > 2 ∧ 2 * min u v + 9 * max u v > 5

/-- Full symmetrized central kite `Ω_sym`. -/
def OmegaSym (u v : ℚ) : Prop :=
  0 < u ∧ u < 1 / 2 ∧ 0 < v ∧ v < 1 / 2 ∧
    6 * min u v + max u v > 3 ∧ 10 * min u v + 6 * max u v > 7

/-- Full symmetrized union `Ω_full = Ω_wing ∪ Ω_sym`. -/
def OmegaFull (u v : ℚ) : Prop :=
  OmegaWing u v ∨ OmegaSym u v

/-- Full symmetrized single-sided `SP-33` ceiling `Ω_cov`. -/
def OmegaCov (u v : ℚ) : Prop :=
  0 < u ∧ u < 1 / 2 ∧ 0 < v ∧ v < 1 / 2 ∧
    3 * min u v + 2 * max u v > 2 ∧ min u v + 6 * max u v > 3 ∧
    (10 * min u v + 6 * max u v > 7 ∨ 2 * min u v + 9 * max u v > 5)

/-- Exact half-square exhaustion: `Ω_full ∩ {u ≤ v} = Ω_cov ∩ {u ≤ v}` (gap `0`). -/
theorem omega_full_half_iff_omega_cov_half (u v : ℚ) :
    OmegaFullHalf u v ↔ OmegaCovHalf u v := by
  unfold OmegaFullHalf OmegaWingHalf OmegaSymHalf OmegaCovHalf
  constructor
  · rintro (⟨h0, huv, hv, h1, h2⟩ | ⟨h0, huv, hv, h1, h2⟩)
    · refine ⟨h0, huv, hv, h1, by linarith, Or.inr h2⟩
    · refine ⟨h0, huv, hv, by linarith, by linarith, Or.inl h2⟩
  · rintro ⟨h0, huv, hv, h32, h16, h106 | h29⟩
    · by_cases h : 2 * u + 9 * v > 5
      · exact Or.inl ⟨h0, huv, hv, h32, h⟩
      · exact Or.inr ⟨h0, huv, hv, by linarith, h106⟩
    · exact Or.inl ⟨h0, huv, hv, h32, h29⟩

/-- Exact full-square exhaustion theorem: `Ω_full = Ω_cov` (gap `0`). -/
theorem omega_full_iff_omega_cov (u v : ℚ) :
    OmegaFull u v ↔ OmegaCov u v := by
  unfold OmegaFull OmegaWing OmegaSym OmegaCov
  constructor
  · rintro (⟨hu0, hu1, hv0, hv1, h1, h2⟩ | ⟨hu0, hu1, hv0, hv1, h1, h2⟩)
    · have hle : min u v ≤ max u v := min_le_max
      exact ⟨hu0, hu1, hv0, hv1, h1, by linarith, Or.inr h2⟩
    · have hle : min u v ≤ max u v := min_le_max
      exact ⟨hu0, hu1, hv0, hv1, by linarith, by linarith, Or.inl h2⟩
  · rintro ⟨hu0, hu1, hv0, hv1, h32, h16, h106 | h29⟩
    · by_cases h : 2 * min u v + 9 * max u v > 5
      · exact Or.inl ⟨hu0, hu1, hv0, hv1, h32, h⟩
      · exact Or.inr ⟨hu0, hu1, hv0, hv1, by linarith, h106⟩
    · exact Or.inl ⟨hu0, hu1, hv0, hv1, h32, h29⟩

/-- Symmetry decomposition of `Ω_wing`. -/
theorem omega_wing_iff_sym (u v : ℚ) :
    OmegaWing u v ↔ OmegaWingHalf u v ∨ OmegaWingHalf v u := by
  unfold OmegaWing OmegaWingHalf
  rcases le_total u v with h | h
  · simp [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨hu0, _, _, hv1, h1, h2⟩; exact Or.inl ⟨hu0, h, hv1, h1, h2⟩
    · rintro (⟨hu0, _, hv1, h1, h2⟩ | ⟨hv0, hvu, hu1, h1, h2⟩)
      · exact ⟨hu0, by linarith, by linarith, hv1, h1, h2⟩
      · have heq : u = v := le_antisymm h hvu
        subst heq; exact ⟨hv0, hu1, hv0, hu1, h1, h2⟩
  · simp [min_eq_right h, max_eq_left h]
    constructor
    · rintro ⟨_, hu1, hv0, _, h1, h2⟩; exact Or.inr ⟨hv0, h, hu1, h1, h2⟩
    · rintro (⟨hu0, huv, hv1, h1, h2⟩ | ⟨hv0, _, hu1, h1, h2⟩)
      · have heq : u = v := le_antisymm huv h
        subst heq; exact ⟨hu0, hv1, hu0, hv1, h1, h2⟩
      · exact ⟨by linarith, hu1, hv0, by linarith, h1, h2⟩

/-- `Ω_old` is strictly contained in `Ω_full`. -/
theorem omega_old_subset_omega_full (u v : ℚ) (h : OmegaOld u v) : OmegaFull u v := by
  rw [omega_full_iff_omega_cov]
  rcases h with ⟨hu0, hu1, hv0, hv1, h45⟩
  have hle : min u v ≤ max u v := min_le_max
  have hmx : max u v < 1 / 2 := max_lt hu1 hv1
  refine ⟨hu0, hu1, hv0, hv1, by linarith, by linarith, ?_⟩
  by_cases h1 : 10 * min u v + 6 * max u v > 7
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Strict inclusion witnessed by `(11/25, 11/25) ∈ Ω_full \ Ω_old`. -/
theorem omega_old_ssubset_omega_full :
    ∃ u v : ℚ, OmegaFull u v ∧ ¬ OmegaOld u v := by
  refine ⟨11 / 25, 11 / 25, ?_, ?_⟩
  · right; unfold OmegaSym; norm_num
  · unfold OmegaOld; norm_num

/-- Diagonal characterization: `Ω_old` starts at `4/9`, `Ω_full` starts at `7/16`. -/
theorem omega_full_diag_iff (u : ℚ) : OmegaFull u u ↔ 7 / 16 < u ∧ u < 1 / 2 := by
  rw [omega_full_iff_omega_cov]
  unfold OmegaCov
  constructor
  · rintro ⟨_, hlt, _, _, _, _, h | h⟩ <;> simp only [min_self, max_self] at h <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2, by linarith, h2, by simp; linarith, by simp; linarith,
      Or.inl (by simp; linarith)⟩

/-- Wing boundary lower bound: every `(u, v) ∈ Ω_wing ∩ {u ≤ v}` has `u > 1/3`. -/
theorem omega_wing_half_gt_third (u v : ℚ) (h : OmegaWingHalf u v) : 1 / 3 < u := by
  rcases h with ⟨_, _, hv, h32, _⟩
  linarith

/-- Exact rational twice-area accumulator along a closed polygon vertex list. -/
def shoelaceAux (first : ℚ × ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [p] => p.1 * first.2 - first.1 * p.2
  | p :: q :: rest => (p.1 * q.2 - q.1 * p.2) + shoelaceAux first (q :: rest)

/-- Exact rational polygon area via the shoelace formula. -/
def polyArea : List (ℚ × ℚ) → ℚ
  | [] => 0
  | p :: rest => |shoelaceAux p (p :: rest)| / 2

/-- Vertex list of `Ω_old ∩ {u ≤ v}` (closed triangle). -/
def vertsOldHalf : List (ℚ × ℚ) := [(1 / 2, 1 / 2), (3 / 8, 1 / 2), (4 / 9, 4 / 9)]

/-- Vertex list of `Ω_wing ∩ {u ≤ v}`. -/
def vertsWingHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23), (5 / 11, 5 / 11)]

/-- Vertex list of `Ω_sym ∩ {u ≤ v}`. -/
def vertsSymHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (5 / 12, 1 / 2), (11 / 26, 6 / 13), (7 / 16, 7 / 16)]

/-- Vertex list of `(Ω_old ∪ Ω_wing) ∩ {u ≤ v}` (purely elementary union). -/
def vertsElemHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23), (11 / 26, 6 / 13), (4 / 9, 4 / 9)]

/-- Vertex list of `Ω_full ∩ {u ≤ v}` (exact `SP-33` ceiling). -/
def vertsFullHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23), (11 / 26, 6 / 13), (7 / 16, 7 / 16)]

/-- Signed cross-product determinant `(p2 - p1) × (p3 - p1)`. -/
def triArea (p1 p2 p3 : ℚ × ℚ) : ℚ :=
  |((p2.1 - p1.1) * (p3.2 - p1.2) - (p3.1 - p1.1) * (p2.2 - p1.2))| / 2

/-- Closed convex-triangle membership predicate (barycentric coordinates). -/
def inTriClosed (p1 p2 p3 : ℚ × ℚ) (u v : ℚ) : Prop :=
  ∃ t1 t2 t3 : ℚ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
    u = t1 * p1.1 + t2 * p2.1 + t3 * p3.1 ∧
    v = t1 * p1.2 + t2 * p2.2 + t3 * p3.2

/-- Exact symmetrized area of `Ω_old`: `1 / 144`. -/
theorem area_old : 2 * polyArea vertsOldHalf = 1 / 144 := by
  norm_num [polyArea, vertsOldHalf, shoelaceAux]

/-- Exact symmetrized area of `Ω_wing`: `29 / 3036`. -/
theorem area_wing : 2 * polyArea vertsWingHalf = 29 / 3036 := by
  norm_num [polyArea, vertsWingHalf, shoelaceAux]

/-- Exact symmetrized area of `Ω_sym`: `7 / 1248`. -/
theorem area_sym : 2 * polyArea vertsSymHalf = 7 / 1248 := by
  norm_num [polyArea, vertsSymHalf, shoelaceAux]

/-- Exact symmetrized area of `Ω_old ∪ Ω_wing` (elementary 5-branch): `107 / 10764`. -/
theorem area_elem : 2 * polyArea vertsElemHalf = 107 / 10764 := by
  norm_num [polyArea, vertsElemHalf, shoelaceAux]

/-- Exact symmetrized area of `Ω_full = Ω_cov`: `293 / 28704`. -/
theorem area_full : 2 * polyArea vertsFullHalf = 293 / 28704 := by
  norm_num [polyArea, vertsFullHalf, shoelaceAux]

/-- Exact polygon-membership proof for closure of `Ω_old ∩ {u ≤ v}`. -/
theorem mem_old_half_closure_iff (u v : ℚ) :
    (0 ≤ u ∧ u ≤ v ∧ v ≤ 1 / 2 ∧ 4 * u + 5 * v ≥ 4) ↔
      inTriClosed (1 / 2, 1 / 2) (3 / 8, 1 / 2) (4 / 9, 4 / 9) u v := by
  constructor
  · rintro ⟨_, huv, hv, h45⟩
    refine ⟨8 * u + 10 * v - 8, 8 * v - 8 * u, 9 - 18 * v,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact fan triangulation of `(Ω_old ∪ Ω_wing) ∩ {u ≤ v}` closure (`area = 107 / 10764`). -/
theorem elem_half_triangulation_iff (u v : ℚ) :
    (0 ≤ u ∧ u ≤ v ∧ v ≤ 1 / 2 ∧
      ((4 * u + 5 * v ≥ 4) ∨ (3 * u + 2 * v ≥ 2 ∧ 2 * u + 9 * v ≥ 5))) ↔
      inTriClosed (1 / 2, 1 / 2) (1 / 3, 1 / 2) (8 / 23, 11 / 23) u v ∨
      inTriClosed (1 / 2, 1 / 2) (8 / 23, 11 / 23) (11 / 26, 6 / 13) u v ∨
      inTriClosed (1 / 2, 1 / 2) (11 / 26, 6 / 13) (4 / 9, 4 / 9) u v := by
  constructor
  · rintro ⟨_, huv, hv, h⟩
    have h32 : 3 * u + 2 * v ≥ 2 := by
      rcases h with h45 | ⟨h32, _⟩ <;> linarith
    have h29 : 2 * u + 9 * v ≥ 5 ∨ 4 * u + 5 * v ≥ 4 := by
      rcases h with h45 | ⟨_, h29⟩
      · exact Or.inr h45
      · exact Or.inl h29
    by_cases hAC : 7 * v - u ≥ 3
    · left
      exact ⟨6 * u + 4 * v - 4, 42 * v - 6 * u - 18, 23 - 46 * v,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hAD : 2 * v - u ≥ 1 / 2
      · right; left
        have h29' : 2 * u + 9 * v ≥ 5 := by
          rcases h29 with h29 | h45 <;> linarith
        exact ⟨4 * u + 18 * v - 10, (92 / 5) * v - (46 / 5) * u - 23 / 5,
          78 / 5 + (26 / 5) * u - (182 / 5) * v,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · right; right
        have h45' : 4 * u + 5 * v ≥ 4 := by
          rcases h29 with h29 | h45 <;> linarith
        exact ⟨8 * u + 10 * v - 8, 26 * v - 26 * u, 9 + 18 * u - 36 * v,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩ |
            ⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩ |
            ⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩)
    · exact ⟨by linarith, by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩

/-- Exact fan triangulation of `Ω_full ∩ {u ≤ v}` closure (`area = 293 / 28704`). -/
theorem full_half_triangulation_iff (u v : ℚ) :
    (0 ≤ u ∧ u ≤ v ∧ v ≤ 1 / 2 ∧
      ((3 * u + 2 * v ≥ 2 ∧ 2 * u + 9 * v ≥ 5) ∨ (6 * u + v ≥ 3 ∧ 10 * u + 6 * v ≥ 7))) ↔
      inTriClosed (1 / 2, 1 / 2) (1 / 3, 1 / 2) (8 / 23, 11 / 23) u v ∨
      inTriClosed (1 / 2, 1 / 2) (8 / 23, 11 / 23) (11 / 26, 6 / 13) u v ∨
      inTriClosed (1 / 2, 1 / 2) (11 / 26, 6 / 13) (7 / 16, 7 / 16) u v := by
  constructor
  · rintro ⟨_, huv, hv, h⟩
    have h32 : 3 * u + 2 * v ≥ 2 := by
      rcases h with ⟨h32, _⟩ | ⟨h61, h106⟩ <;> linarith
    by_cases hAC : 7 * v - u ≥ 3
    · left
      exact ⟨6 * u + 4 * v - 4, 42 * v - 6 * u - 18, 23 - 46 * v,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hAD : 2 * v - u ≥ 1 / 2
      · right; left
        have h29' : 2 * u + 9 * v ≥ 5 := by
          rcases h with ⟨_, h29⟩ | ⟨_, h106⟩ <;> linarith
        exact ⟨4 * u + 18 * v - 10, (92 / 5) * v - (46 / 5) * u - 23 / 5,
          78 / 5 + (26 / 5) * u - (182 / 5) * v,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · right; right
        have h106' : 10 * u + 6 * v ≥ 7 := by
          rcases h with ⟨_, h29⟩ | ⟨_, h106⟩ <;> linarith
        exact ⟨10 * u + 6 * v - 7, 26 * v - 26 * u, 8 + 16 * u - 32 * v,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩ |
            ⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩ |
            ⟨t1, t2, t3, ht1, ht2, ht3, hsum, rfl, rfl⟩)
    · exact ⟨by linarith, by linarith, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, by linarith, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Exact fan triangulation areas sum to `area_elem = 107 / 10764` and `area_full = 293 / 28704`. -/
theorem elem_and_full_tri_areas :
    2 * (triArea (1 / 2, 1 / 2) (1 / 3, 1 / 2) (8 / 23, 11 / 23) +
         triArea (1 / 2, 1 / 2) (8 / 23, 11 / 23) (11 / 26, 6 / 13) +
         triArea (1 / 2, 1 / 2) (11 / 26, 6 / 13) (4 / 9, 4 / 9)) = 107 / 10764 ∧
    2 * (triArea (1 / 2, 1 / 2) (1 / 3, 1 / 2) (8 / 23, 11 / 23) +
         triArea (1 / 2, 1 / 2) (8 / 23, 11 / 23) (11 / 26, 6 / 13) +
         triArea (1 / 2, 1 / 2) (11 / 26, 6 / 13) (7 / 16, 7 / 16)) = 293 / 28704 := by
  unfold triArea; norm_num

/-! ## Section 4: All 4 Lichtman (2023) `thm:DI12` Inequalities (`θ_KS = 7/32`) -/

/-- Kim–Sarnak exponent `θ_KS = 7/32`. -/
def thetaKS : ℚ := 7 / 32

/-- `thm:DI12` target log-exponent `T`. -/
def di12T (u v z1 z2 K : ℚ) : ℚ := 4 - 2 * u - 2 * v - K - z1 - z2

/-- `thm:DI12` term 1. -/
def di12t1 (θ u v z1 z2 K : ℚ) : ℚ :=
  θ + (1 - v - z1) + z1 + max K (z2 + z1) + max (1 - v - z1) (1 - u - z2 + z2)

/-- `thm:DI12` term 2. -/
def di12t2 (θ _u _v z1 z2 K : ℚ) : ℚ :=
  (1 + θ) + K + z2 + z1

/-- `thm:DI12` term 3. -/
def di12t3 (θ u v z1 z2 K : ℚ) : ℚ :=
  (1 - v - z1) + z1 + 2 * θ * ((1 - v - z1) + (1 - u - z2) + z2 / 2) +
    (1 - θ) * max K (z2 + z1) + (1 - 2 * θ) * max (1 - v - z1) (1 - u - z2 + z2)

/-- `thm:DI12` term 4. -/
def di12t4 (_θ u _v _z1 z2 K : ℚ) : ℚ :=
  2 * (1 - u - z2) + K + z2

/-- Minimum margin across all 4 `thm:DI12` terms. -/
def di12Margin (θ u v z1 z2 K : ℚ) : ℚ :=
  min (min (di12T u v z1 z2 K - di12t1 θ u v z1 z2 K)
           (di12T u v z1 z2 K - di12t2 θ u v z1 z2 K))
      (min (di12T u v z1 z2 K - di12t3 θ u v z1 z2 K)
           (di12T u v z1 z2 K - di12t4 θ u v z1 z2 K))

/-- Monotonicity: for `0 ≤ θ ≤ 1/2`, `u ≤ v`, `0 ≤ z1`, `0 ≤ z2`, `0 ≤ K`,
all 4 `thm:DI12` margins are minimized at the top corner `(bMinus v u, bMinus u v, 1 - u - v)`. -/
theorem di12_margin_mono (θ u v z1 z2 K : ℚ)
    (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (huv : u ≤ v)
    (hz1_lo : 0 ≤ z1) (hz1_hi : z1 ≤ bMinus v u)
    (_hz2_lo : 0 ≤ z2) (hz2_hi : z2 ≤ bMinus u v)
    (_hK_lo : 0 ≤ K) (hK_hi : K ≤ 1 - u - v) :
    di12Margin θ u v (bMinus v u) (bMinus u v) (1 - u - v) ≤ di12Margin θ u v z1 z2 K := by
  unfold di12Margin di12T di12t1 di12t2 di12t3 di12t4 bMinus at *
  have hm1_top : max (1 - v - (3 / 2 - 2 * v - u)) (1 - u - (3 / 2 - 2 * u - v) + (3 / 2 - 2 * u - v)) = 1 - u := by
    rw [sub_add_cancel]; apply max_eq_right; linarith
  have hm1_cur : max (1 - v - z1) (1 - u - z2 + z2) = 1 - u := by
    rw [sub_add_cancel]; apply max_eq_right; linarith
  have hm2_top : max (1 - u - v) (3 / 2 - 2 * u - v + (3 / 2 - 2 * v - u)) = 3 - 3 * u - 3 * v := by
    have : 1 - u - v ≤ 3 - 3 * u - 3 * v := by linarith
    rw [max_eq_right (by linarith)]; ring
  have hm2_le : max K (z2 + z1) ≤ 3 - 3 * u - 3 * v := by
    apply max_le <;> linarith
  rw [hm1_top, hm1_cur, hm2_top]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact le_trans (min_le_left _ _ |>.trans (min_le_left _ _)) (by linarith)
  · exact le_trans (min_le_left _ _ |>.trans (min_le_right _ _)) (by linarith)
  · refine le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) ?_
    have hK_step : (2 - θ) * max K (z2 + z1) ≤ (2 - θ) * (3 - 3 * u - 3 * v) := by nlinarith
    have hsum_step : 0 ≤ (1 - θ) * (3 - 3 * u - 3 * v - max K (z2 + z1)) := by nlinarith
    nlinarith [le_max_left K (z2 + z1), le_max_right K (z2 + z1)]
  · exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _)) (by linarith)

/-- Exact closed form of all 4 `thm:DI12` margins at the top corner for `u ≤ v ≤ 1/2`. -/
theorem di12_top_corner_formula (θ u v : ℚ) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    di12Margin θ u v (bMinus v u) (bMinus u v) (1 - u - v) =
      min (6 * u + 6 * v - 5 - θ)
          (min (6 * u + 6 * v - 5 + θ * (11 / 2 - 7 * u - 6 * v))
               (2 * u + 2 * v - 2 * (1 - u - (3 / 2 - 2 * u - v)) - (1 - u - v) -
                  (3 / 2 - 2 * u - v))) := by
  unfold di12Margin di12T di12t1 di12t2 di12t3 di12t4 bMinus
  have hm1 : max (1 - v - (3 / 2 - 2 * v - u)) (1 - u - (3 / 2 - 2 * u - v) + (3 / 2 - 2 * u - v)) = 1 - u := by
    rw [sub_add_cancel]; apply max_eq_right; linarith
  have hm2 : max (1 - u - v) (3 / 2 - 2 * u - v + (3 / 2 - 2 * v - u)) = 3 - 3 * u - 3 * v := by
    rw [max_eq_right (by linarith)]; ring
  rw [hm1, hm2]
  have h1 : 4 - 2 * u - 2 * v - (1 - u - v) - (3 / 2 - 2 * v - u) - (3 / 2 - 2 * u - v) -
      (θ + (1 - v - (3 / 2 - 2 * v - u)) + (3 / 2 - 2 * v - u) + (3 - 3 * u - 3 * v) + (1 - u)) =
      6 * u + 6 * v - 5 - θ := by ring
  have h2 : 4 - 2 * u - 2 * v - (1 - u - v) - (3 / 2 - 2 * v - u) - (3 / 2 - 2 * u - v) -
      (1 + θ + (1 - u - v) + (3 / 2 - 2 * u - v) + (3 / 2 - 2 * v - u)) =
      6 * u + 6 * v - 5 - θ := by ring
  have h3 : 4 - 2 * u - 2 * v - (1 - u - v) - (3 / 2 - 2 * v - u) - (3 / 2 - 2 * u - v) -
      ((1 - v - (3 / 2 - 2 * v - u)) + (3 / 2 - 2 * v - u) +
        2 * θ * ((1 - v - (3 / 2 - 2 * v - u)) + (1 - u - (3 / 2 - 2 * u - v)) +
          (3 / 2 - 2 * u - v) / 2) +
        (1 - θ) * (3 - 3 * u - 3 * v) + (1 - 2 * θ) * (1 - u)) =
      6 * u + 6 * v - 5 + θ * (11 / 2 - 7 * u - 6 * v) := by ring
  have h4 : 4 - 2 * u - 2 * v - (1 - u - v) - (3 / 2 - 2 * v - u) - (3 / 2 - 2 * u - v) -
      (2 * (1 - u - (3 / 2 - 2 * u - v)) + (1 - u - v) + (3 / 2 - 2 * u - v)) =
      2 * u + 2 * v - 2 * (1 - u - (3 / 2 - 2 * u - v)) - (1 - u - v) -
        (3 / 2 - 2 * u - v) := by ring
  rw [h1, h2, h3, h4, min_self]

/-- All 4 Lichtman `thm:DI12` inequalities (`θ_KS = 7/32`) hold strictly with margin `> 1/32`
across the entire `Ω_sym ∩ {u ≤ v}` and for all `(z1, z2, K)` in the full box. -/
theorem di12_holds_on_omega_sym_half (u v z1 z2 K : ℚ)
    (hsym : OmegaSymHalf u v)
    (hz1_lo : 0 ≤ z1) (hz1_hi : z1 ≤ bMinus v u)
    (hz2_lo : 0 ≤ z2) (hz2_hi : z2 ≤ bMinus u v)
    (hK_lo : 0 ≤ K) (hK_hi : K ≤ 1 - u - v) :
    1 / 32 < di12Margin thetaKS u v z1 z2 K := by
  rcases hsym with ⟨hu0, huv, hv, h61, h106⟩
  have hmono := di12_margin_mono thetaKS u v z1 z2 K
    (by unfold thetaKS; norm_num) (by unfold thetaKS; norm_num) huv
    hz1_lo hz1_hi hz2_lo hz2_hi hK_lo hK_hi
  refine lt_of_lt_of_le ?_ hmono
  rw [di12_top_corner_formula thetaKS u v huv (le_of_lt hv)]
  unfold thetaKS
  refine lt_min ?_ (lt_min ?_ ?_) <;> linarith

/-- Exact `thm:DI12` margins at all 4 vertices of `Ω_sym ∩ {u ≤ v}` (`≥ 1/32`). -/
theorem di12_vertex_margins :
    di12Margin thetaKS (7 / 16) (7 / 16) (bMinus (7 / 16) (7 / 16)) (bMinus (7 / 16) (7 / 16)) (1 - 7 / 16 - 7 / 16) = 1 / 32 ∧
    di12Margin thetaKS (11 / 26) (6 / 13) (bMinus (6 / 13) (11 / 26)) (bMinus (11 / 26) (6 / 13)) (1 - 11 / 26 - 6 / 13) = 37 / 416 ∧
    di12Margin thetaKS (5 / 12) (1 / 2) (bMinus (1 / 2) (5 / 12)) (bMinus (5 / 12) (1 / 2)) (1 - 5 / 12 - 1 / 2) = 9 / 32 ∧
    di12Margin thetaKS (1 / 2) (1 / 2) (bMinus (1 / 2) (1 / 2)) (bMinus (1 / 2) (1 / 2)) (1 - 1 / 2 - 1 / 2) = 25 / 32 := by
  unfold di12Margin di12T di12t1 di12t2 di12t3 di12t4 bMinus thetaKS
  norm_num

/-- Exact `thm:DI12` diagonal wall: margin vanishes at `u = v = 167/384` (`< 7/16`). -/
theorem di12_exact_wall :
    di12Margin thetaKS (167 / 384) (167 / 384)
      (bMinus (167 / 384) (167 / 384)) (bMinus (167 / 384) (167 / 384))
      (1 - 167 / 384 - 167 / 384) = 0 ∧
    (167 / 384 : ℚ) < 7 / 16 := by
  unfold di12Margin di12T di12t1 di12t2 di12t3 di12t4 bMinus thetaKS
  norm_num

/-! ## Section 5: Theorem B.1 (5-Branch) & B.2 (4-Branch) Exponents, Coverage & Coprimality -/

/-- Exact algebraic exponent inequalities on `Ω_wing ∩ {u ≤ v}` (Theorem B.1). -/
theorem wing_exponent_inequalities (u v : ℚ) (h : OmegaWingHalf u v) :
    let c := 1 - u
    let bm := bMinus u v
    let bp := bPlus v
    c + 2 * bm < 3 * bp ∧
    4 * bm < 3 * bp ∧
    c < 2 * bp ∧
    2 * u + v > 1 ∧
    bm < c - bm ∧
    c - bp / 2 < bp := by
  rcases h with ⟨hu0, huv, hv, h32, h29⟩
  unfold bMinus bPlus
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact algebraic exponent inequalities on `Ω_sym ∩ {u ≤ v}` (Theorem B.2). -/
theorem sym_exponent_inequalities (u v : ℚ) (h : OmegaSymHalf u v) :
    let c := 1 - u
    let bm := bMinus u v
    let bp := bPlus v
    3 * u + 2 * v > 2 ∧
    u + 6 * v > 3 ∧
    10 * u + 6 * v > 7 ∧
    bm < c - 2 * bm ∧
    c < 2 * bp := by
  rcases h with ⟨hu0, huv, hv, h61, h106⟩
  unfold bMinus bPlus
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Automatic `Nat.Coprime a b` from `y`-rough `a`, `y`-smooth `S_b ∣ b`, and
`P^+(a) < P^-(b / S_b)`. -/
theorem coprime_of_rough_smooth_sep {a b S_b y : ℕ}
    (hS : S_b ∣ b)
    (ha_rough : ∀ p : ℕ, p.Prime → p ∣ a → y < p)
    (hS_smooth : ∀ p : ℕ, p.Prime → p ∣ S_b → p ≤ y)
    (hsep : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ a → q ∣ b / S_b → p < q) :
    Nat.Coprime a b := by
  have hb_eq : b = S_b * (b / S_b) := (Nat.mul_div_cancel' hS).symm
  rw [hb_eq, Nat.coprime_mul_iff_right]
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a S_b)
    have hpS : p ∣ S_b := dvd_trans hpd (Nat.gcd_dvd_right a S_b)
    have := ha_rough p hp hpa
    have := hS_smooth p hp hpS
    omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a (b / S_b))
    have hpb : p ∣ b / S_b := dvd_trans hpd (Nat.gcd_dvd_right a (b / S_b))
    exact lt_irrefl p (hsep p p hp hp hpa hpb)

/-- Helper: finds the minimal prefix product `S * ∏_{i < r} qs[i]` that reaches `T_minus`. -/
def firstPrefixAtLeast (T_minus : ℕ) : ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | acc, [] => (acc, [], [])
  | acc, q :: rest =>
    let acc' := acc * q
    if T_minus ≤ acc' then (acc', [q], rest)
    else
      let res := firstPrefixAtLeast T_minus acc' rest
      (res.1, q :: res.2.1, res.2.2)

private lemma firstPrefixAtLeast_prod (T_minus acc : ℕ) (qs : List ℕ) :
    let res := firstPrefixAtLeast T_minus acc qs
    res.1 = acc * res.2.1.prod ∧ res.2.1 ++ res.2.2 = qs := by
  induction qs generalizing acc with
  | nil => simp [firstPrefixAtLeast]
  | cons q rest ih =>
    simp only [firstPrefixAtLeast]
    split_ifs with h
    · simp
    · obtain ⟨hp, happ⟩ := ih (acc * q)
      refine ⟨?_, ?_⟩
      · simpa [List.prod_cons, mul_assoc] using hp
      · simp [happ]

private lemma firstPrefixAtLeast_ge {T_minus acc : ℕ} {qs : List ℕ}
    (h_tot : T_minus ≤ acc * qs.prod) :
    T_minus ≤ (firstPrefixAtLeast T_minus acc qs).1 := by
  induction qs generalizing acc with
  | nil => simpa [firstPrefixAtLeast] using h_tot
  | cons q rest ih =>
    simp only [firstPrefixAtLeast]
    split_ifs with h
    · exact h
    · apply ih
      simpa [List.prod_cons, mul_assoc] using h_tot

private lemma firstPrefixAtLeast_prev_lt {T_minus acc : ℕ} {qs : List ℕ}
    (h_acc : acc < T_minus) (h_tot : T_minus ≤ acc * qs.prod) :
    ∀ (pre' : List ℕ) (last : ℕ),
      (firstPrefixAtLeast T_minus acc qs).2.1 = pre' ++ [last] →
      acc * pre'.prod < T_minus ∧
      (firstPrefixAtLeast T_minus acc qs).1 = acc * pre'.prod * last := by
  induction qs generalizing acc with
  | nil =>
    intro pre' last heq
    simp [firstPrefixAtLeast] at heq
  | cons q rest ih =>
    intro pre' last heq
    simp only [firstPrefixAtLeast] at heq ⊢
    split_ifs at heq ⊢ with h
    · have hp : pre' = [] := by
        cases pre' with
        | nil => rfl
        | cons a as => simp at heq
      have hl : last = q := by subst hp; exact (by simpa using heq : q = last).symm
      subst hp; subst hl
      simp [h_acc]
    · have hlt' : acc * q < T_minus := Nat.lt_of_not_ge h
      cases pre' with
      | nil =>
        have hnil : (firstPrefixAtLeast T_minus (acc * q) rest).2.1 = [] := by
          simp only [List.nil_append, List.cons.injEq] at heq; exact heq.2
        have htot' : T_minus ≤ (acc * q) * rest.prod := by
          simpa [List.prod_cons, mul_assoc] using h_tot
        have hge := firstPrefixAtLeast_ge htot'
        have hpr := (firstPrefixAtLeast_prod T_minus (acc * q) rest).1
        rw [hnil, List.prod_nil, mul_one] at hpr
        omega
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        have htot' : T_minus ≤ (acc * q) * rest.prod := by
          simpa [List.prod_cons, mul_assoc] using h_tot
        obtain ⟨hprev, hcur⟩ := ih hlt' htot' as last hrest
        exact ⟨by simpa [List.prod_cons, mul_assoc] using hprev,
               by simpa [List.prod_cons, mul_assoc] using hcur⟩

private lemma prod_ge_pow_of_pairwise_gt :
    ∀ (qs : List ℕ) (last : ℕ),
      List.Pairwise (· > ·) (qs ++ [last]) →
      last ^ qs.length ≤ qs.prod
  | [], _, _ => by simp
  | q :: rest, last, hpw => by
    rw [List.cons_append, List.pairwise_cons] at hpw
    have hq_gt : q > last := hpw.1 last (by simp)
    have hih := prod_ge_pow_of_pairwise_gt rest last hpw.2
    rw [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (le_of_lt hq_gt) hih

private lemma coprime_list_prod_of_gt {p : ℕ} (hp : p.Prime) {ls : List ℕ}
    (hls : ∀ q ∈ ls, q.Prime ∧ q < p) : Nat.Coprime p ls.prod := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    refine ⟨?_, ih fun r hr => hls r (by simp [hr])⟩
    have ⟨hq_p, hq_lt⟩ := hls q (by simp)
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have heq := (hq_p.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    omega

private lemma coprime_nat_list_prod_of_lt {p : ℕ} (hp : p.Prime) {ls : List ℕ}
    (hls : ∀ q ∈ ls, q.Prime ∧ p < q) : Nat.Coprime p ls.prod := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    refine ⟨?_, ih fun r hr => hls r (by simp [hr])⟩
    have ⟨hq_p, hq_lt⟩ := hls q (by simp)
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have heq := (hq_p.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    omega

private lemma coprime_prod_prod_of_disjoint_lt {l1 l2 : List ℕ}
    (h1 : ∀ p ∈ l1, p.Prime) (h2 : ∀ q ∈ l2, q.Prime)
    (hlt : ∀ p ∈ l1, ∀ q ∈ l2, p < q) :
    Nat.Coprime l1.prod l2.prod := by
  induction l1 with
  | nil => simp
  | cons p rest ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_left]
    exact ⟨coprime_nat_list_prod_of_lt (h1 p (by simp))
        (fun q hq => ⟨h2 q hq, hlt p (by simp) q hq⟩),
      ih (fun r hr => h1 r (by simp [hr])) (fun r hr q hq => hlt r (by simp [hr]) q hq)⟩

private lemma coprime_prod_smooth {ls : List ℕ} {S y : ℕ}
    (h_rough : ∀ q ∈ ls, y < q ∧ q.Prime)
    (hS_smooth : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ y) :
    Nat.Coprime ls.prod S := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_left]
    refine ⟨?_, ih fun r hr => h_rough r (by simp [hr])⟩
    have ⟨hq_gt, hq_p⟩ := h_rough q (by simp)
    rw [hq_p.coprime_iff_not_dvd]
    intro hd
    have := hS_smooth q hq_p hd
    omega

/-- Exact 5-branch descending-greedy case-split coverage (Theorem B.1). -/
theorem wing_five_branch_coverage
    {S C y H D_lam T_minus T_plus : ℕ} {qs : List ℕ}
    (hS_pos : 0 < S) (hS_le : S ≤ H) (hH_lt : H < D_lam)
    (hS_smooth : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ y)
    (h_rough : ∀ q ∈ qs, y < q ∧ q.Prime)
    (h_desc : List.Pairwise (· > ·) qs)
    (hC_eq : C = S * qs.prod)
    (h_nonempty : qs ≠ [])
    (h_SD2_lt_Tp : H * D_lam ^ 2 < T_plus)
    (h_Tm4_lt_Tp3 : T_minus ^ 4 < T_plus ^ 3)
    (h_CS_lt_DTp : C * H < D_lam * T_plus)
    (h_Tm2_lt_C : T_minus ^ 2 < C)
    (h_CTm2_lt_Tp3 : C * T_minus ^ 2 < T_plus ^ 3)
    (h_Tp_lt_C : T_plus < C)
    (h_S_lt_Tm : S < T_minus)
    (h_Tm_le_C : T_minus ≤ C) :
    (∃ P R, qs.head? = some P ∧ C = P * R ∧ R ≤ D_lam) ∨
    (∃ a b, a * b = C ∧ 2 ≤ a ∧ T_minus ≤ b ∧ b ≤ T_plus ∧ Nat.Coprime a b) := by
  cases qs with
  | nil => exact absurd rfl h_nonempty
  | cons P rest =>
    set R := S * rest.prod
    have hP_mem : P ∈ P :: rest := by simp
    have hP_prime : P.Prime := (h_rough P hP_mem).2
    have hC_PR : C = P * R := by rw [hC_eq, List.prod_cons]; ring
    have hpw_cons := List.pairwise_cons.mp h_desc
    have hrest_lt_P : ∀ q ∈ rest, q < P := fun q hq => hpw_cons.1 q hq
    have hrest_rough : ∀ q ∈ rest, y < q ∧ q.Prime := fun q hq => h_rough q (by simp [hq])
    have hD_pos : 0 < D_lam := by omega
    have hH_pos : 0 < H := by omega
    by_cases hR : R ≤ D_lam
    · exact Or.inl ⟨P, R, rfl, hC_PR, hR⟩
    · have hR_gt : D_lam < R := Nat.lt_of_not_ge hR
      by_cases hP_big : T_minus < P
      · -- Branch 3: a = rest.prod, b = P * S
        right
        refine ⟨rest.prod, P * S, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hC_PR]; dsimp [R]; ring
        · have h1 : S < S * rest.prod := lt_of_le_of_lt hS_le (lt_trans hH_lt hR_gt)
          have h2 : 1 < rest.prod := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_left S hle; linarith
          exact h2
        · exact le_trans (le_of_lt hP_big) (Nat.le_mul_of_pos_right P hS_pos)
        · have hRP : D_lam * (P * S) < D_lam * T_plus := by
            have h1 : D_lam * P < R * P := Nat.mul_lt_mul_of_pos_right hR_gt hP_prime.pos
            rw [mul_comm R P, ← hC_PR] at h1
            have h2 : (D_lam * P) * S < C * S := Nat.mul_lt_mul_of_pos_right h1 hS_pos
            have h3 : C * S ≤ C * H := Nat.mul_le_mul_left C hS_le
            calc D_lam * (P * S) = (D_lam * P) * S := by ring
              _ < C * S := h2
              _ ≤ C * H := h3
              _ < D_lam * T_plus := h_CS_lt_DTp
          exact le_of_lt (Nat.lt_of_mul_lt_mul_left hRP)
        · rw [Nat.coprime_mul_iff_right]
          exact ⟨(coprime_list_prod_of_gt hP_prime
              (fun q hq => ⟨(hrest_rough q hq).2, hrest_lt_P q hq⟩)).symm,
            coprime_prod_smooth hrest_rough hS_smooth⟩
      · have hP_le_Tm : P ≤ T_minus := Nat.le_of_not_lt hP_big
        by_cases hP_ge_D : D_lam ≤ P
        · -- Branch 2: a = P, b = R
          right
          refine ⟨P, R, hC_PR.symm, hP_prime.two_le, ?_, ?_, ?_⟩
          · have h1 : T_minus * P < R * P := by
              have hTm2 : T_minus * P ≤ T_minus ^ 2 := by
                calc T_minus * P ≤ T_minus * T_minus := Nat.mul_le_mul_left T_minus hP_le_Tm
                  _ = T_minus ^ 2 := by ring
              have hC_RP : C = R * P := by rw [hC_PR, mul_comm]
              exact lt_of_le_of_lt hTm2 (hC_RP ▸ h_Tm2_lt_C)
            exact le_of_lt (Nat.lt_of_mul_lt_mul_right h1)
          · have h1 : D_lam * R < D_lam * T_plus := by
              calc D_lam * R ≤ P * R := Nat.mul_le_mul_right R hP_ge_D
                _ = C := hC_PR.symm
                _ = C * 1 := by ring
                _ ≤ C * H := Nat.mul_le_mul_left C hH_pos
                _ < D_lam * T_plus := h_CS_lt_DTp
            exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
          · rw [Nat.coprime_mul_iff_right]
            refine ⟨hP_prime.coprime_iff_not_dvd.mpr fun hd => ?_,
              coprime_list_prod_of_gt hP_prime (fun q hq => ⟨(hrest_rough q hq).2, hrest_lt_P q hq⟩)⟩
            have := hS_smooth P hP_prime hd
            have := (h_rough P hP_mem).1
            omega
        · -- Branch 1: P < D_lam
          have hP_lt_D : P < D_lam := Nat.lt_of_not_ge hP_ge_D
          have hall_lt_D : ∀ q ∈ P :: rest, q < D_lam := fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hmem
            · exact hP_lt_D
            · exact lt_trans (hrest_lt_P q hmem) hP_lt_D
          set res := firstPrefixAtLeast T_minus S (P :: rest) with hres_def
          clear_value res
          have hres_spec := firstPrefixAtLeast_prod T_minus S (P :: rest)
          rw [← hres_def] at hres_spec
          have hprod_eq : res.1 = S * res.2.1.prod := hres_spec.1
          have happ_eq : res.2.1 ++ res.2.2 = P :: rest := hres_spec.2
          have hres_ge : T_minus ≤ res.1 := by
            rw [hres_def]; exact firstPrefixAtLeast_ge (hC_eq ▸ h_Tm_le_C)
          have hpre_ne : res.2.1 ≠ [] := by
            intro hnil; rw [hnil, List.prod_nil, mul_one] at hprod_eq; omega
          set pre' := res.2.1.dropLast with hpre'_def
          set last := res.2.1.getLast hpre_ne with hlast_def
          have hpre_split : res.2.1 = pre' ++ [last] := (List.dropLast_append_getLast hpre_ne).symm
          have ⟨hprev_lt, hcur_eq⟩ := firstPrefixAtLeast_prev_lt h_S_lt_Tm (hC_eq ▸ h_Tm_le_C)
            pre' last (by rw [← hres_def]; exact hpre_split)
          rw [← hres_def] at hcur_eq
          clear_value pre' last
          have hpw_pre : List.Pairwise (· > ·) (pre' ++ [last]) := by
            have : List.Pairwise (· > ·) (res.2.1 ++ res.2.2) := happ_eq.symm ▸ h_desc
            rw [hpre_split] at this
            exact (List.pairwise_append.mp this).1
          have hlast_mem : last ∈ P :: rest := by
            rw [← happ_eq, hpre_split]; simp
          have hlast_lt_D : last < D_lam := hall_lt_D last hlast_mem
          have hC_split : C = res.2.2.prod * res.1 := by
            rw [hC_eq, ← happ_eq, List.prod_append, hprod_eq]; ring
          by_cases h1A : res.1 ≤ T_plus
          · -- Branch 1A: a = res.2.2.prod, b = res.1 = S * res.2.1.prod
            right
            refine ⟨res.2.2.prod, res.1, hC_split.symm, ?_, hres_ge, h1A, ?_⟩
            · by_contra ha
              have hle1 : res.2.2.prod ≤ 1 := by omega
              have hCle : C ≤ res.1 := by rw [hC_split]; simpa using Nat.mul_le_mul_right res.1 hle1
              exact absurd (lt_of_lt_of_le h_Tp_lt_C hCle) (not_lt_of_ge h1A)
            · have hpw_full : List.Pairwise (· > ·) (res.2.1 ++ res.2.2) := happ_eq.symm ▸ h_desc
              have hlt_all := (List.pairwise_append.mp hpw_full).2.2
              have hr1 : ∀ p ∈ res.2.1, p.Prime := fun p hp =>
                (h_rough p (by rw [← happ_eq]; exact List.mem_append_left _ hp)).2
              have hr2 : ∀ q ∈ res.2.2, y < q ∧ q.Prime := fun q hq =>
                h_rough q (by rw [← happ_eq]; exact List.mem_append_right _ hq)
              rw [hprod_eq, Nat.coprime_mul_iff_right]
              exact ⟨coprime_prod_smooth hr2 hS_smooth,
                coprime_prod_prod_of_disjoint_lt
                  (fun q hq => (hr2 q hq).2) hr1
                  (fun q hq p hp => hlt_all p hp q hq)⟩
          · -- Branch 1B: res.1 > T_plus forces pre'.length = 2 (r = 3)!
            have hres_gt_Tp : T_plus < res.1 := Nat.lt_of_not_ge h1A
            have hlen_eq : pre'.length = 2 := by
              have h0 : pre'.length ≠ 0 := by
                intro hz
                have hnil : pre' = [] := List.eq_nil_of_length_eq_zero hz
                rw [hnil, List.prod_nil, mul_one] at hcur_eq
                have hle : S * last ≤ H * D_lam ^ 2 := by
                  calc S * last ≤ H * D_lam := Nat.mul_le_mul hS_le (le_of_lt hlast_lt_D)
                    _ ≤ H * (D_lam * D_lam) := Nat.mul_le_mul_left H (Nat.le_mul_self D_lam)
                    _ = H * D_lam ^ 2 := by ring
                omega
              have h1 : pre'.length ≠ 1 := by
                intro ho
                obtain ⟨q1, hq1_eq⟩ := List.length_eq_one_iff.mp ho
                have hq1_mem : q1 ∈ P :: rest := by
                  rw [← happ_eq, hpre_split, hq1_eq]; simp
                have hq1_lt_D : q1 < D_lam := hall_lt_D q1 hq1_mem
                rw [hq1_eq, List.prod_singleton] at hcur_eq
                have hle : S * q1 * last ≤ H * D_lam ^ 2 := by
                  calc S * q1 * last ≤ H * D_lam * D_lam :=
                        Nat.mul_le_mul (Nat.mul_le_mul hS_le (le_of_lt hq1_lt_D)) (le_of_lt hlast_lt_D)
                    _ = H * D_lam ^ 2 := by ring
                omega
              have hlt3 : pre'.length < 3 := by
                by_contra hge
                have hge3 : 3 ≤ pre'.length := Nat.le_of_not_lt hge
                have hpow : last ^ 3 ≤ pre'.prod :=
                  le_trans (Nat.pow_le_pow_right (h_rough last hlast_mem).2.pos hge3)
                    (prod_ge_pow_of_pairwise_gt pre' last hpw_pre)
                have hlast3_lt : last ^ 3 < T_minus := by
                  have : pre'.prod ≤ S * pre'.prod := Nat.le_mul_of_pos_left _ hS_pos
                  omega
                have hres_lt : res.1 < T_minus * last := by
                  rw [hcur_eq]; exact Nat.mul_lt_mul_of_pos_right hprev_lt (h_rough last hlast_mem).2.pos
                have hcube : res.1 ^ 3 < T_minus ^ 4 := by
                  have h1' : res.1 ^ 3 < (T_minus * last) ^ 3 :=
                    Nat.pow_lt_pow_left hres_lt (by norm_num)
                  have h2' : (T_minus * last) ^ 3 = T_minus ^ 3 * last ^ 3 := by ring
                  have h3' : T_minus ^ 3 * last ^ 3 < T_minus ^ 3 * T_minus :=
                    Nat.mul_lt_mul_of_pos_left hlast3_lt (pow_pos (by omega) 3)
                  have h4' : T_minus ^ 3 * T_minus = T_minus ^ 4 := by ring
                  linarith
                have hTp3_lt : T_plus ^ 3 < res.1 ^ 3 := Nat.pow_lt_pow_left hres_gt_Tp (by norm_num)
                omega
              omega
            obtain ⟨q1, q2, hpre_pair⟩ := List.length_eq_two.mp hlen_eq
            have hpw_123 : List.Pairwise (· > ·) [q1, q2, last] := by
              have htmp : pre' ++ [last] = [q1, q2, last] := by rw [hpre_pair]; rfl
              rwa [htmp] at hpw_pre
            simp only [List.pairwise_cons] at hpw_123
            have hq1_gt_q2 : q2 < q1 := hpw_123.1 q2 (by simp)
            have hq1_gt_q3 : last < q1 := hpw_123.1 last (by simp)
            have hq2_gt_q3 : last < q2 := hpw_123.2.1 last (by simp)
            have hpre_full : res.2.1 = [q1, q2, last] := by rw [hpre_split, hpre_pair]; rfl
            have hpw_full : List.Pairwise (· > ·) ([q1, q2, last] ++ res.2.2) := by
              rwa [← hpre_full, happ_eq]
            have hq3_gt_suf : ∀ q ∈ res.2.2, q < last := fun q hq =>
              (List.pairwise_append.mp hpw_full).2.2 last (by simp) q hq
            have hq1_prime : q1.Prime := (h_rough q1 (by rw [← happ_eq, hpre_full]; simp)).2
            have hq2_prime : q2.Prime := (h_rough q2 (by rw [← happ_eq, hpre_full]; simp)).2
            have hq3_prime : last.Prime := (h_rough last hlast_mem).2
            have hq2_rough : y < q2 := (h_rough q2 (by rw [← happ_eq, hpre_full]; simp)).1
            have hq3_rough : y < last := (h_rough last hlast_mem).1
            have hcur_eq' : res.1 = S * q1 * q2 * last := by
              rw [hpre_pair] at hcur_eq
              simpa [List.prod_cons, mul_assoc] using hcur_eq
            have hprev_lt' : S * q1 * q2 < T_minus := by
              rw [hpre_pair] at hprev_lt
              simpa [List.prod_cons, mul_assoc] using hprev_lt
            -- Branch 1B: a = q2 * last, b = S * q1 * res.2.2.prod
            right
            refine ⟨q2 * last, S * q1 * res.2.2.prod, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hC_split, hcur_eq']; ring
            · have h2q2 : 2 ≤ q2 := hq2_prime.two_le
              have h2q3 : 2 ≤ last := hq3_prime.two_le
              calc 2 ≤ 2 * 2 := by norm_num
                _ ≤ q2 * last := Nat.mul_le_mul h2q2 h2q3
            · -- b = C / (q2 * last) > C / T_minus > T_minus
              have hq23_lt_Tm : q2 * last < T_minus := by
                have h1 : q2 * last < q1 * q2 := by
                  rw [mul_comm q1 q2]
                  exact Nat.mul_lt_mul_of_pos_left hq1_gt_q3 hq2_prime.pos
                have h2 : q1 * q2 ≤ S * (q1 * q2) := Nat.le_mul_of_pos_left _ hS_pos
                calc q2 * last < q1 * q2 := h1
                  _ ≤ S * (q1 * q2) := h2
                  _ = S * q1 * q2 := by ring
                  _ < T_minus := hprev_lt'
              have hba : T_minus * (q2 * last) < (S * q1 * res.2.2.prod) * (q2 * last) := by
                have hTm2 : T_minus * (q2 * last) ≤ T_minus ^ 2 := by
                  calc T_minus * (q2 * last) ≤ T_minus * T_minus := Nat.mul_le_mul_left T_minus (le_of_lt hq23_lt_Tm)
                    _ = T_minus ^ 2 := by ring
                have hC_ba : C = (S * q1 * res.2.2.prod) * (q2 * last) := by rw [hC_split, hcur_eq']; ring
                exact lt_of_le_of_lt hTm2 (hC_ba ▸ h_Tm2_lt_C)
              exact le_of_lt (Nat.lt_of_mul_lt_mul_right hba)
            · -- b < T_plus from C * T_minus^2 < T_plus^3 and last * T_minus > T_plus
              have hq3Tm : T_plus < last * T_minus := by
                calc T_plus < res.1 := hres_gt_Tp
                  _ = (S * q1 * q2) * last := by rw [hcur_eq']
                  _ < T_minus * last := Nat.mul_lt_mul_of_pos_right hprev_lt' hq3_prime.pos
                  _ = last * T_minus := mul_comm _ _
              have hTp2_lt : T_plus ^ 2 < (q2 * last) * T_minus ^ 2 := by
                have h1 : T_plus ^ 2 < (last * T_minus) ^ 2 :=
                  Nat.pow_lt_pow_left hq3Tm (by norm_num)
                have h2 : last ^ 2 < q2 * last := by
                  rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hq2_gt_q3 hq3_prime.pos
                have h3 : last ^ 2 * T_minus ^ 2 < (q2 * last) * T_minus ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right h2 (pow_pos (by omega) 2)
                calc T_plus ^ 2 < (last * T_minus) ^ 2 := h1
                  _ = last ^ 2 * T_minus ^ 2 := by ring
                  _ < (q2 * last) * T_minus ^ 2 := h3
              have hb_pos : 0 < S * q1 * res.2.2.prod := by
                have : 0 < res.2.2.prod := List.prod_pos fun q hq =>
                  (h_rough q (by rw [← happ_eq]; exact List.mem_append_right _ hq)).2.pos
                exact Nat.mul_pos (Nat.mul_pos hS_pos hq1_prime.pos) this
              have hb_lt : (S * q1 * res.2.2.prod) * T_plus ^ 2 < T_plus * T_plus ^ 2 := by
                have hba : (S * q1 * res.2.2.prod) * (q2 * last) = C := by rw [hC_split, hcur_eq']; ring
                calc (S * q1 * res.2.2.prod) * T_plus ^ 2
                    < (S * q1 * res.2.2.prod) * ((q2 * last) * T_minus ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hTp2_lt hb_pos
                  _ = C * T_minus ^ 2 := by rw [← mul_assoc, hba]
                  _ < T_plus ^ 3 := h_CTm2_lt_Tp3
                  _ = T_plus * T_plus ^ 2 := by ring
              exact le_of_lt (Nat.lt_of_mul_lt_mul_right hb_lt)
            · -- Coprime (q2 * last) (S * q1 * res.2.2.prod)
              have hsuf_rough : ∀ q ∈ res.2.2, y < q ∧ q.Prime := fun q hq =>
                h_rough q (by rw [← happ_eq]; exact List.mem_append_right _ hq)
              have ha_cop_S : Nat.Coprime (q2 * last) S := by
                rw [Nat.coprime_mul_iff_left]
                exact ⟨hq2_prime.coprime_iff_not_dvd.mpr fun hd => by
                    have := hS_smooth q2 hq2_prime hd; omega,
                  hq3_prime.coprime_iff_not_dvd.mpr fun hd => by
                    have := hS_smooth last hq3_prime hd; omega⟩
              have ha_cop_q1 : Nat.Coprime (q2 * last) q1 := by
                rw [Nat.coprime_mul_iff_left]
                exact ⟨(hq1_prime.coprime_iff_not_dvd.mpr fun hd => by
                    have := (hq2_prime.eq_one_or_self_of_dvd q1 hd).resolve_left hq1_prime.ne_one; omega).symm,
                  (hq1_prime.coprime_iff_not_dvd.mpr fun hd => by
                    have := (hq3_prime.eq_one_or_self_of_dvd q1 hd).resolve_left hq1_prime.ne_one; omega).symm⟩
              have ha_cop_suf : Nat.Coprime (q2 * last) res.2.2.prod := by
                rw [Nat.coprime_mul_iff_left]
                exact ⟨coprime_list_prod_of_gt hq2_prime (fun q hq => ⟨(hsuf_rough q hq).2, lt_trans (hq3_gt_suf q hq) hq2_gt_q3⟩),
                  coprime_list_prod_of_gt hq3_prime (fun q hq => ⟨(hsuf_rough q hq).2, hq3_gt_suf q hq⟩)⟩
              rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
              exact ⟨⟨ha_cop_S, ha_cop_q1⟩, ha_cop_suf⟩

/-- Exact 4-branch descending-greedy + complement case-split coverage (Theorem B.2). -/
theorem sym_four_branch_coverage
    {S C y H T_minus T_plus : ℕ} {qs : List ℕ}
    (hS_pos : 0 < S) (hS_le : S ≤ H) (hH_lt : H < T_minus)
    (hS_smooth : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ y)
    (h_rough : ∀ q ∈ qs, y < q ∧ q.Prime)
    (h_desc : List.Pairwise (· > ·) qs)
    (hC_eq : C = S * qs.prod)
    (h_nonempty : qs ≠ [])
    (h_Tm3_lt_C : T_minus ^ 3 < C)
    (h_CH_lt_Tp2 : C * H < T_plus ^ 2)
    (h_Tp_lt_C : T_plus < C)
    (h_Tm_le_C : T_minus ≤ C) :
    (∃ P R, qs.head? = some P ∧ C = P * R ∧ R ≤ T_minus) ∨
    (∃ a b, a * b = C ∧ 2 ≤ a ∧ T_minus ≤ b ∧ b ≤ T_plus ∧ Nat.Coprime a b) := by
  cases qs with
  | nil => exact absurd rfl h_nonempty
  | cons P rest =>
    set R := S * rest.prod
    have hP_mem : P ∈ P :: rest := by simp
    have hP_prime : P.Prime := (h_rough P hP_mem).2
    have hC_PR : C = P * R := by rw [hC_eq, List.prod_cons]; ring
    have hpw_cons := List.pairwise_cons.mp h_desc
    have hrest_lt_P : ∀ q ∈ rest, q < P := fun q hq => hpw_cons.1 q hq
    have hrest_rough : ∀ q ∈ rest, y < q ∧ q.Prime := fun q hq => h_rough q (by simp [hq])
    have hH_pos : 0 < H := by omega
    by_cases hR : R ≤ T_minus
    · exact Or.inl ⟨P, R, rfl, hC_PR, hR⟩
    · have hR_gt : T_minus < R := Nat.lt_of_not_ge hR
      by_cases hP_big : T_plus < P * H
      · -- Branch 3: a = P, b = R
        right
        refine ⟨P, R, hC_PR.symm, hP_prime.two_le, le_of_lt hR_gt, ?_, ?_⟩
        · have h1 : T_plus * R < T_plus * T_plus := by
            have hPHR : (P * H) * R = C * H := by rw [mul_right_comm, ← hC_PR]
            calc T_plus * R < (P * H) * R := Nat.mul_lt_mul_of_pos_right hP_big (by omega)
              _ = C * H := hPHR
              _ < T_plus ^ 2 := h_CH_lt_Tp2
              _ = T_plus * T_plus := by ring
          exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
        · rw [Nat.coprime_mul_iff_right]
          refine ⟨hP_prime.coprime_iff_not_dvd.mpr fun hd => ?_,
            coprime_list_prod_of_gt hP_prime (fun q hq => ⟨(hrest_rough q hq).2, hrest_lt_P q hq⟩)⟩
          have := hS_smooth P hP_prime hd
          have := (h_rough P hP_mem).1
          omega
      · have hPH_le : P * H ≤ T_plus := Nat.le_of_not_lt hP_big
        by_cases hP_ge : T_minus ≤ P
        · -- Branch 2: a = rest.prod, b = P * S
          right
          refine ⟨rest.prod, P * S, by rw [hC_PR]; dsimp [R]; ring, ?_, ?_, ?_, ?_⟩
          · have h1 : S < S * rest.prod := lt_of_le_of_lt hS_le (lt_trans hH_lt hR_gt)
            by_contra hle; push Not at hle
            have : S * rest.prod ≤ S * 1 := Nat.mul_le_mul_left S (by omega)
            linarith
          · exact le_trans hP_ge (Nat.le_mul_of_pos_right P hS_pos)
          · exact le_trans (Nat.mul_le_mul_left P hS_le) hPH_le
          · rw [Nat.coprime_mul_iff_right]
            exact ⟨(coprime_list_prod_of_gt hP_prime (fun q hq => ⟨(hrest_rough q hq).2, hrest_lt_P q hq⟩)).symm,
              coprime_prod_smooth hrest_rough hS_smooth⟩
        · -- Branch 1: P < T_minus
          have hP_lt : P < T_minus := Nat.lt_of_not_ge hP_ge
          set res := firstPrefixAtLeast T_minus S (P :: rest) with hres_def
          clear_value res
          have hres_spec := firstPrefixAtLeast_prod T_minus S (P :: rest)
          rw [← hres_def] at hres_spec
          have hprod_eq : res.1 = S * res.2.1.prod := hres_spec.1
          have happ_eq : res.2.1 ++ res.2.2 = P :: rest := hres_spec.2
          have hres_ge : T_minus ≤ res.1 := by
            rw [hres_def]; exact firstPrefixAtLeast_ge (hC_eq ▸ h_Tm_le_C)
          have hpre_ne : res.2.1 ≠ [] := by
            intro hnil; rw [hnil, List.prod_nil, mul_one] at hprod_eq; omega
          set pre' := res.2.1.dropLast with hpre'_def
          set last := res.2.1.getLast hpre_ne with hlast_def
          have hpre_split : res.2.1 = pre' ++ [last] := (List.dropLast_append_getLast hpre_ne).symm
          have hS_lt_Tm : S < T_minus := lt_of_le_of_lt hS_le hH_lt
          have ⟨hprev_lt, hcur_eq⟩ := firstPrefixAtLeast_prev_lt hS_lt_Tm
            (hC_eq ▸ h_Tm_le_C) pre' last (by rw [← hres_def]; exact hpre_split)
          rw [← hres_def] at hcur_eq
          clear_value pre' last
          have hlast_mem : last ∈ P :: rest := by rw [← happ_eq, hpre_split]; simp
          have hlast_lt : last < T_minus := by
            rcases List.mem_cons.mp hlast_mem with hlp | hmem
            · rw [hlp]; exact hP_lt
            · exact lt_trans (hrest_lt_P last hmem) hP_lt
          have hC_split : C = res.2.2.prod * res.1 := by
            rw [hC_eq, ← happ_eq, List.prod_append, hprod_eq]; ring
          have hpw_full : List.Pairwise (· > ·) (res.2.1 ++ res.2.2) := happ_eq.symm ▸ h_desc
          have hlt_all := (List.pairwise_append.mp hpw_full).2.2
          have hr1 : ∀ p ∈ res.2.1, y < p ∧ p.Prime := fun p hp =>
            h_rough p (by rw [← happ_eq]; exact List.mem_append_left _ hp)
          have hr2 : ∀ q ∈ res.2.2, y < q ∧ q.Prime := fun q hq =>
            h_rough q (by rw [← happ_eq]; exact List.mem_append_right _ hq)
          have hcop_12 : Nat.Coprime res.2.1.prod res.2.2.prod :=
            (coprime_prod_prod_of_disjoint_lt
              (fun q hq => (hr2 q hq).2)
              (fun p hp => (hr1 p hp).2)
              (fun q hq p hp => hlt_all p hp q hq)).symm
          by_cases h1A : res.1 ≤ T_plus
          · -- Branch 1A: a = res.2.2.prod, b = res.1
            right
            refine ⟨res.2.2.prod, res.1, hC_split.symm, ?_, hres_ge, h1A, ?_⟩
            · by_contra ha
              have hCle : C ≤ res.1 := by rw [hC_split]; simpa using Nat.mul_le_mul_right res.1 (by omega : res.2.2.prod ≤ 1)
              exact absurd (lt_of_lt_of_le h_Tp_lt_C hCle) (not_lt_of_ge h1A)
            · rw [hprod_eq, Nat.coprime_mul_iff_right]
              exact ⟨coprime_prod_smooth hr2 hS_smooth, hcop_12.symm⟩
          · -- Branch 1B-comp: a = res.2.1.prod, b = S * res.2.2.prod
            right
            have hres_gt_Tp : T_plus < res.1 := Nat.lt_of_not_ge h1A
            have hres_lt_Tm2 : res.1 < T_minus ^ 2 := by
              rw [hcur_eq]
              calc S * pre'.prod * last < T_minus * T_minus :=
                    Nat.mul_lt_mul'' hprev_lt hlast_lt
                _ = T_minus ^ 2 := by ring
            refine ⟨res.2.1.prod, S * res.2.2.prod, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hC_split, hprod_eq]; ring
            · have hS_lt_res : S < S * res.2.1.prod := by
                rw [← hprod_eq]; exact lt_of_le_of_lt hS_le (lt_of_lt_of_le hH_lt hres_ge)
              by_contra ha
              have : S * res.2.1.prod ≤ S * 1 := Nat.mul_le_mul_left S (by omega)
              linarith
            · -- b = S * C / res.1 > C / T_minus^2 > T_minus (by T_minus^3 < C, i.e. 10u + 6v > 7)
              have hb_gt : T_minus * res.1 < (S * res.2.2.prod) * res.1 := by
                calc T_minus * res.1 < T_minus * T_minus ^ 2 :=
                      Nat.mul_lt_mul_of_pos_left hres_lt_Tm2 (by omega)
                  _ = T_minus ^ 3 := by ring
                  _ < C := h_Tm3_lt_C
                  _ ≤ S * C := Nat.le_mul_of_pos_left C hS_pos
                  _ = (S * res.2.2.prod) * res.1 := by rw [hC_split]; ring
              exact le_of_lt (Nat.lt_of_mul_lt_mul_right hb_gt)
            · -- b = S * res.2.2.prod = S * C / res.1 < C * H / T_plus < T_plus
              have hb_lt : (S * res.2.2.prod) * T_plus < T_plus * T_plus := by
                have hba : (S * res.2.2.prod) * res.1 = S * C := by rw [hC_split]; ring
                calc (S * res.2.2.prod) * T_plus
                    < (S * res.2.2.prod) * res.1 := Nat.mul_lt_mul_of_pos_left hres_gt_Tp (by
                        have : 0 < res.2.2.prod := List.prod_pos fun q hq => (hr2 q hq).2.pos
                        exact Nat.mul_pos hS_pos this)
                  _ = S * C := hba
                  _ ≤ H * C := Nat.mul_le_mul_right C hS_le
                  _ = C * H := mul_comm _ _
                  _ < T_plus ^ 2 := h_CH_lt_Tp2
                  _ = T_plus * T_plus := by ring
              exact le_of_lt (Nat.lt_of_mul_lt_mul_right hb_lt)
            · rw [Nat.coprime_mul_iff_right]
              exact ⟨coprime_prod_smooth hr1 hS_smooth, hcop_12⟩

/-! ## Section 6: Exact `SP-33` Brick-Wall Witnesses -/

/-- Exact Dirichlet convolution `(μ * μ)(n) = ∑_{d ∣ n} μ(d) μ(n / d)`. -/
def fMuMu (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ArithmeticFunction.moebius (n / d)

/-- Free-factor approximation `W_λ(C) = - ∑_{d ∣ C, d ≤ D} (μ * μ)(d)`. -/
def freeFactorW (D C : ℕ) : ℤ :=
  - ∑ d ∈ C.divisors.filter (· ≤ D), fMuMu d

/-- Residual factor `F_λ(C) = μ(C) - W_λ(C)`. -/
def residualF (D C : ℕ) : ℤ :=
  ArithmeticFunction.moebius C - freeFactorW D C

private lemma fMuMu_one : fMuMu 1 = 1 := by
  unfold fMuMu; simp

private lemma fMuMu_prime {p : ℕ} (hp : p.Prime) : fMuMu p = -2 := by
  unfold fMuMu
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp [ArithmeticFunction.moebius_apply_prime hp, Nat.div_self hp.pos]

/-- General 3-prime `SP-33` brick wall: for any primes `p1 < p2 < p3` with `p3 < p1 * p2`,
`W_{p3}(p1*p2*p3) = 5` and `F_{p3}(p1*p2*p3) = -6 ≠ 0`. -/
theorem brick_wall_three_prime {p1 p2 p3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3_lt : p3 < p1 * p2) :
    freeFactorW p3 (p1 * p2 * p3) = 5 ∧ residualF p3 (p1 * p2 * p3) = -6 := by
  have h13 : p1 < p3 := lt_trans h12 h23
  have hC_pos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos
  have hfilt : (p1 * p2 * p3).divisors.filter (· ≤ p3) = {1, p1, p2, p3} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      have h1 : d ∣ p1 * p2 ∨ p3 ∣ d := by
        by_cases h : p3 ∣ d
        · exact Or.inr h
        · exact Or.inl ((hp3.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd)
      rcases h1 with hd12 | h3d
      · have h2 : d ∣ p1 ∨ p2 ∣ d := by
          by_cases h : p2 ∣ d
          · exact Or.inr h
          · exact Or.inl ((hp2.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd12)
        rcases h2 with hd1 | h2d
        · rcases hp1.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> simp
        · rcases h2d with ⟨k, rfl⟩
          have hk : k ∣ p1 := (Nat.mul_dvd_mul_iff_left hp2.pos).mp (by
            rwa [mul_comm p1 p2] at hd12)
          rcases hp1.eq_one_or_self_of_dvd k hk with rfl | rfl
          · simp
          · exfalso; nlinarith
      · rcases h3d with ⟨k, rfl⟩
        have hk : k = 1 := by
          have hk0 : k ≠ 0 := by
            rintro hz; rw [hz, mul_zero] at hd
            exact hC_pos.ne' (Nat.eq_zero_of_zero_dvd hd)
          have hk_le : k ≤ 1 := by
            by_contra hk_gt
            have : 2 ≤ k := by omega
            have := hp3.pos; nlinarith
          omega
        subst hk; simp
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · exact ⟨⟨one_dvd _, hC_pos.ne'⟩, hp3.one_le⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right p1 p2) p3, hC_pos.ne'⟩, le_of_lt h13⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left p2 p1) p3, hC_pos.ne'⟩, le_of_lt h23⟩
      · exact ⟨⟨dvd_mul_left p3 (p1 * p2), hC_pos.ne'⟩, le_rfl⟩
  have hW : freeFactorW p3 (p1 * p2 * p3) = 5 := by
    unfold freeFactorW
    rw [hfilt]
    rw [Finset.sum_insert (by simp [hp1.ne_one.symm, hp2.ne_one.symm, hp3.ne_one.symm])]
    rw [Finset.sum_insert (by simp [h12.ne, h13.ne])]
    rw [Finset.sum_insert (by simp [h23.ne])]
    rw [Finset.sum_singleton, fMuMu_one, fMuMu_prime hp1, fMuMu_prime hp2, fMuMu_prime hp3]
    norm_num
  have hmuC : ArithmeticFunction.moebius (p1 * p2 * p3) = -1 := by
    have hcop12 : Nat.Coprime p1 p2 := hp1.coprime_iff_not_dvd.mpr fun hd => by
      have := (hp2.eq_one_or_self_of_dvd p1 hd).resolve_left hp1.ne_one; omega
    have hcop123 : Nat.Coprime (p1 * p2) p3 := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨hp1.coprime_iff_not_dvd.mpr fun hd => by
          have := (hp3.eq_one_or_self_of_dvd p1 hd).resolve_left hp1.ne_one; omega,
        hp2.coprime_iff_not_dvd.mpr fun hd => by
          have := (hp3.eq_one_or_self_of_dvd p2 hd).resolve_left hp2.ne_one; omega⟩
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop123,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop12,
        ArithmeticFunction.moebius_apply_prime hp1,
        ArithmeticFunction.moebius_apply_prime hp2,
        ArithmeticFunction.moebius_apply_prime hp3]
    norm_num
  exact ⟨hW, by unfold residualF; rw [hmuC, hW]; norm_num⟩

/-- General 2-prime `SP-33` brick wall: for any primes `p1 < p2`,
`W_{p2}(p1*p2) = 3` and `F_{p2}(p1*p2) = -2 ≠ 0`. -/
theorem brick_wall_two_prime {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2) :
    freeFactorW p2 (p1 * p2) = 3 ∧ residualF p2 (p1 * p2) = -2 := by
  have hC_pos : 0 < p1 * p2 := Nat.mul_pos hp1.pos hp2.pos
  have hfilt : (p1 * p2).divisors.filter (· ≤ p2) = {1, p1, p2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      by_cases h2 : p2 ∣ d
      · rcases h2 with ⟨k, rfl⟩
        have hk : k = 1 := by
          have hk0 : k ≠ 0 := by
            rintro hz; rw [hz, mul_zero] at hd
            exact hC_pos.ne' (Nat.eq_zero_of_zero_dvd hd)
          have hk_le : k ≤ 1 := by
            by_contra hk_gt
            have : 2 ≤ k := by omega
            have := hp2.pos; nlinarith
          omega
        subst hk; simp
      · have hd1 : d ∣ p1 := (hp2.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_right hd
        rcases hp1.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> simp
    · rintro (hd | hd | hd) <;> rw [hd]
      · exact ⟨⟨one_dvd _, hC_pos.ne'⟩, hp2.one_le⟩
      · exact ⟨⟨dvd_mul_right p1 p2, hC_pos.ne'⟩, le_of_lt h12⟩
      · exact ⟨⟨dvd_mul_left p2 p1, hC_pos.ne'⟩, le_rfl⟩
  have hW : freeFactorW p2 (p1 * p2) = 3 := by
    unfold freeFactorW
    rw [hfilt]
    rw [Finset.sum_insert (by simp [hp1.ne_one.symm, hp2.ne_one.symm])]
    rw [Finset.sum_insert (by simp [h12.ne])]
    rw [Finset.sum_singleton, fMuMu_one, fMuMu_prime hp1, fMuMu_prime hp2]
    norm_num
  have hmuC : ArithmeticFunction.moebius (p1 * p2) = 1 := by
    have hcop12 : Nat.Coprime p1 p2 := hp1.coprime_iff_not_dvd.mpr fun hd => by
      have := (hp2.eq_one_or_self_of_dvd p1 hd).resolve_left hp1.ne_one; omega
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop12,
        ArithmeticFunction.moebius_apply_prime hp1,
        ArithmeticFunction.moebius_apply_prime hp2]
    norm_num
  exact ⟨hW, by unfold residualF; rw [hmuC, hW]; norm_num⟩

/-- Concrete 3-prime witness at `u = v = 7/16`: `(b_-, b_+, c) = (3/16, 5/16, 9/16)`,
`C = 101 * 103 * 107`, `W = +5`, `F = -6`, and all divisor exponents avoid `(3/16, 5/16)`. -/
theorem brick_wall_three_prime_concrete :
    bMinus (7 / 16) (7 / 16) = 3 / 16 ∧
    bPlus (7 / 16) = 5 / 16 ∧
    (1 - 7 / 16 : ℚ) = 9 / 16 ∧
    freeFactorW 107 (101 * 103 * 107) = 5 ∧
    residualF 107 (101 * 103 * 107) = -6 := by
  have h3 := brick_wall_three_prime (p1 := 101) (p2 := 103) (p3 := 107)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by unfold bMinus; norm_num, by unfold bPlus; norm_num, by norm_num, h3.1, h3.2⟩

/-- Concrete 2-prime witness at `(u, v) = (1/3, 1/2)`: `(b_-, b_+, c) = (1/3, 1/2, 2/3)`,
`C = 101 * 103`, `W = +3`, `F = -2`, and all divisor exponents avoid `(1/3, 1/2)`. -/
theorem brick_wall_two_prime_concrete :
    bMinus (1 / 3) (1 / 2) = 1 / 3 ∧
    bPlus (1 / 2) = 1 / 2 ∧
    (1 - 1 / 3 : ℚ) = 2 / 3 ∧
    freeFactorW 103 (101 * 103) = 3 ∧
    residualF 103 (101 * 103) = -2 := by
  have h2 := brick_wall_two_prime (p1 := 101) (p2 := 103)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by unfold bMinus; norm_num, by unfold bPlus; norm_num, by norm_num, h2.1, h2.2⟩

end NapIntegerParity
