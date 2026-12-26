import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Harmonic Obstructions, WZS Lemma 5.1, and 6-Mark Chen Rational Bridge

Author: `nap`

Contents:
1. Axis 1 (`Theorem 1.1` & `Theorem 1.2`): Exact inner prime-dilation Möbius cancellation on
   `M_{≤ Y}(p * m0)` and log-weighted `Z_{≤ Y}(p * m0)`, plus exact dilation invariance of `w_-`.
2. Axis 2 (`Theorem 2.1`): Exact mean-centering invariance under constant shifts, discrete Gowers
   `U^2`, `U^3`, `U^4` correlation sums and additive energy `addEnergy4`, exact `w_-` parity
   blindness (`g_{w_-} = g_{true} - 1`), sign invariance (`w_- - 1 = -g_{true}`), and complex
   phase/nilsequence shift identity.
3. Axis 3 (`Theorem 3.1`): Universal `2 × 2` `p`-adic carry Markov matrix `carryMat p x` matching
   exact base-`p` digit carry transitions, with column stochasticity, nonnegativity, universal
   determinant `1 / p`, common eigenvector `![1, -1]` with eigenvalue `1 / p`, arbitrary-sequence
   `k`-step decay `(1 / p)^k`, and binary `X = 2^K` constant carry vs. `F_2[T]` zero-carry XOR.
4. WZS `arXiv:2612.04863v1` Lemma 5.1 (`W - E ≤ 7 * 1_{Ω ≤ 2}`) with sharpness at `Ω ∈ {1, 2}`
   and prime-factor specialization, exact depth `0..6` selective Buchstab telescoping algebra
   (covering `G_4`, `G_5`, `G_{6,up}`, `G_{6,mid}`, `G_{6,same}`), and the conditional `D_{1,2} > 2 H_N`
   and `Real.log (1 / b_cert)` rational threshold bridge.
-/

namespace NapIntegerParity

open scoped BigOperators
open ArithmeticFunction

/-! ## Section 1: Axis 1 — Inner Prime-Dilation Cancellation (`Theorem 1.1`) -/

private lemma moebius_mul_prime_div_eq_neg {p m0 e : ℕ}
    (hp : p.Prime) (hm0 : Squarefree m0) (hpnd : ¬ p ∣ m0) (he : e ∣ m0) :
    (ArithmeticFunction.moebius ((p * m0) / e) : ℤ) =
      -(ArithmeticFunction.moebius (m0 / e) : ℤ) := by
  have hm0_ne : m0 ≠ 0 := hm0.ne_zero
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero hm0_ne)
  have hmul : e * (m0 / e) = m0 := Nat.mul_div_cancel' he
  have hdiv : (p * m0) / e = p * (m0 / e) := by
    calc
      (p * m0) / e = (p * (e * (m0 / e))) / e := by rw [hmul]
      _ = (e * (p * (m0 / e))) / e := by rw [mul_left_comm]
      _ = p * (m0 / e) := Nat.mul_div_cancel_left _ he_pos
  have hpnd_q : ¬ p ∣ m0 / e := fun hd => hpnd (hd.trans (Nat.div_dvd_of_dvd he))
  have hcop : Nat.Coprime p (m0 / e) := hp.coprime_iff_not_dvd.mpr hpnd_q
  rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

private lemma moebius_mul_prime_div_mul_prime_eq {p m0 e : ℕ}
    (hp : p.Prime) (hm0 : Squarefree m0) (he : e ∣ m0) :
    (ArithmeticFunction.moebius ((p * m0) / (p * e)) : ℤ) =
      (ArithmeticFunction.moebius (m0 / e) : ℤ) := by
  have _ := hm0
  have _ := he
  rw [Nat.mul_div_mul_left _ _ hp.pos]

theorem moebius_inner_dilation_pair_zero {p m0 e : ℕ}
    (hp : p.Prime) (hm0 : Squarefree m0) (hpnd : ¬ p ∣ m0) (he : e ∣ m0) :
    (ArithmeticFunction.moebius ((p * m0) / e) : ℤ) +
      (ArithmeticFunction.moebius ((p * m0) / (p * e)) : ℤ) = 0 := by
  rw [moebius_mul_prime_div_eq_neg hp hm0 hpnd he,
    moebius_mul_prime_div_mul_prime_eq hp hm0 he]
  ring

private lemma sum_divisors_mul_prime_filter_split {α : Type*} [AddCommMonoid α]
    {p m0 cY : ℕ} (hp : p.Prime) (hm0 : m0 ≠ 0) (hpnd : ¬ p ∣ m0) (f : ℕ → α) :
    ∑ e ∈ (p * m0).divisors.filter (· ≤ cY), f e =
      (∑ e ∈ m0.divisors.filter (· ≤ cY / p), (f e + f (p * e))) +
      ∑ e ∈ m0.divisors.filter (fun e => cY / p < e ∧ e ≤ cY), f e := by
  have hpm0 : p * m0 ≠ 0 := mul_ne_zero hp.ne_zero hm0
  have hset : (p * m0).divisors.filter (· ≤ cY) =
      m0.divisors.filter (· ≤ cY) ∪ (m0.divisors.filter (· ≤ cY / p)).image (p * ·) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨he, _⟩, hle⟩
      by_cases hpe : p ∣ e
      · right
        obtain ⟨e', rfl⟩ := hpe
        refine ⟨e', ⟨⟨?_, hm0⟩, ?_⟩, rfl⟩
        · exact (mul_dvd_mul_iff_left hp.ne_zero).mp he
        · rw [Nat.le_div_iff_mul_le hp.pos]
          linarith
      · left
        have hcop : Nat.Coprime e p := (hp.coprime_iff_not_dvd.mpr hpe).symm
        exact ⟨⟨hcop.dvd_of_dvd_mul_left he, hm0⟩, hle⟩
    · rintro (⟨⟨he, _⟩, hle⟩ | ⟨e', ⟨⟨he', _⟩, hle'⟩, rfl⟩)
      · exact ⟨⟨he.trans (dvd_mul_left m0 p), hpm0⟩, hle⟩
      · refine ⟨⟨mul_dvd_mul_left p he', hpm0⟩, ?_⟩
        have hmul : e' * p ≤ cY := (Nat.le_div_iff_mul_le hp.pos).mp hle'
        linarith
  have hdisj1 : Disjoint (m0.divisors.filter (· ≤ cY))
      ((m0.divisors.filter (· ≤ cY / p)).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image] at he1 he2
    obtain ⟨e', _, rfl⟩ := he2
    exact hpnd ((dvd_mul_right p e').trans he1.1.1)
  have hsplit : m0.divisors.filter (· ≤ cY) =
      m0.divisors.filter (· ≤ cY / p) ∪
      m0.divisors.filter (fun e => cY / p < e ∧ e ≤ cY) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    have hdiv_le : cY / p ≤ cY := Nat.div_le_self cY p
    constructor
    · rintro ⟨hd, hle⟩
      by_cases h : e ≤ cY / p
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨hd, by omega, hle⟩
    · rintro (⟨hd, h⟩ | ⟨hd, _, hle⟩)
      · exact ⟨hd, h.trans hdiv_le⟩
      · exact ⟨hd, hle⟩
  have hdisj2 : Disjoint (m0.divisors.filter (· ≤ cY / p))
      (m0.divisors.filter (fun e => cY / p < e ∧ e ≤ cY)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    omega
  rw [hset, Finset.sum_union hdisj1,
    Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab),
    hsplit, Finset.sum_union hdisj2,
    Finset.sum_add_distrib]
  ac_rfl

theorem inner_dilation_unweighted_collapse {p m0 cY : ℕ}
    (hp : p.Prime) (hm0 : Squarefree m0) (hpnd : ¬ p ∣ m0) :
    ∑ e ∈ (p * m0).divisors.filter (· ≤ cY),
      (ArithmeticFunction.moebius ((p * m0) / e) : ℤ) =
    ∑ e ∈ m0.divisors.filter (fun e => cY / p < e ∧ e ≤ cY),
      (ArithmeticFunction.moebius ((p * m0) / e) : ℤ) := by
  rw [sum_divisors_mul_prime_filter_split hp hm0.ne_zero hpnd]
  have hzero : ∑ e ∈ m0.divisors.filter (· ≤ cY / p),
      ((ArithmeticFunction.moebius ((p * m0) / e) : ℤ) +
        (ArithmeticFunction.moebius ((p * m0) / (p * e)) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    exact moebius_inner_dilation_pair_zero hp hm0 hpnd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
  rw [hzero, zero_add]

theorem inner_dilation_log_weighted_collapse {p m0 cY : ℕ} {L : ℝ}
    (hp : p.Prime) (hm0 : Squarefree m0) (hpnd : ¬ p ∣ m0) :
    ∑ e ∈ (p * m0).divisors.filter (· ≤ cY),
      (ArithmeticFunction.moebius ((p * m0) / e) : ℝ) *
        (Real.log (Real.sqrt (p * m0 : ℕ) / (e : ℝ)) / L) =
    -(Real.log (p : ℝ) / L) *
        ∑ e ∈ m0.divisors.filter (· ≤ cY / p),
          (ArithmeticFunction.moebius (m0 / e) : ℝ) +
    ∑ e ∈ m0.divisors.filter (fun e => cY / p < e ∧ e ≤ cY),
      (ArithmeticFunction.moebius ((p * m0) / e) : ℝ) *
        (Real.log (Real.sqrt (p * m0 : ℕ) / (e : ℝ)) / L) := by
  rw [sum_divisors_mul_prime_filter_split hp hm0.ne_zero hpnd]
  have hbulk : ∑ e ∈ m0.divisors.filter (· ≤ cY / p),
      ((ArithmeticFunction.moebius ((p * m0) / e) : ℝ) *
          (Real.log (Real.sqrt (p * m0 : ℕ) / (e : ℝ)) / L) +
        (ArithmeticFunction.moebius ((p * m0) / (p * e)) : ℝ) *
          (Real.log (Real.sqrt (p * m0 : ℕ) / ((p * e : ℕ) : ℝ)) / L)) =
      -(Real.log (p : ℝ) / L) *
        ∑ e ∈ m0.divisors.filter (· ≤ cY / p),
          (ArithmeticFunction.moebius (m0 / e) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hd : e ∣ m0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0.ne_zero)
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1)
    have hsqrt_pos : 0 < Real.sqrt (p * m0 : ℕ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hm0.ne_zero)
    have hratio : Real.sqrt (p * m0 : ℕ) / (e : ℝ) =
        (p : ℝ) * (Real.sqrt (p * m0 : ℕ) / ((p * e : ℕ) : ℝ)) := by
      push_cast
      field_simp [hp_pos.ne', he_pos.ne']
    have hlog : Real.log (Real.sqrt (p * m0 : ℕ) / (e : ℝ)) =
        Real.log (p : ℝ) + Real.log (Real.sqrt (p * m0 : ℕ) / ((p * e : ℕ) : ℝ)) := by
      have hden_pos : (0 : ℝ) < ((p * e : ℕ) : ℝ) := by
        push_cast
        exact mul_pos hp_pos he_pos
      rw [hratio, Real.log_mul hp_pos.ne' (ne_of_gt (div_pos hsqrt_pos hden_pos))]
    have hμ1 : (ArithmeticFunction.moebius ((p * m0) / e) : ℝ) =
        -(ArithmeticFunction.moebius (m0 / e) : ℝ) := by
      exact_mod_cast moebius_mul_prime_div_eq_neg hp hm0 hpnd hd
    have hμ2 : (ArithmeticFunction.moebius ((p * m0) / (p * e)) : ℝ) =
        (ArithmeticFunction.moebius (m0 / e) : ℝ) := by
      exact_mod_cast moebius_mul_prime_div_mul_prime_eq hp hm0 hd
    rw [hμ1, hμ2, hlog]
    ring
  rw [hbulk]

theorem w_minus_dilation_invariant (lam : ℕ → ℤ) {p m n : ℕ}
    (hm : lam (p * m) = lam p * lam m) (hn : lam (p * n) = lam p * lam n)
    (hp_sq : lam p * lam p = 1) :
    1 - lam (p * m) * lam (p * n) = 1 - lam m * lam n := by
  rw [hm, hn]
  have h : lam p * lam m * (lam p * lam n) = (lam p * lam p) * (lam m * lam n) := by ring
  rw [h, hp_sq, one_mul]

/-! ## Section 2: Axis 2 — Higher-Order Fourier Parity Blindness (`Theorem 2.1`) -/

noncomputable def centered {G : Type*} [Fintype G] (g : G → ℝ) (i : G) : ℝ :=
  g i - (∑ j : G, g j) / (Fintype.card G : ℝ)

def multDeriv {G : Type*} [AddCommGroup G] (h : G) (f : G → ℝ) (x : G) : ℝ :=
  f (x + h) * f x

def u2Sum {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ x : G, ∑ h1 : G, ∑ h2 : G,
    f x * f (x + h1) * f (x + h2) * f (x + h1 + h2)

def u3Sum {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ h : G, u2Sum (multDeriv h f)

def u4Sum {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ h : G, u3Sum (multDeriv h f)

noncomputable def addEnergy4 {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  open Classical in
  ∑ a : G, ∑ b : G, ∑ c : G, ∑ d : G,
    if a + b = c + d then f a * f b * f c * f d else 0

theorem centered_invariant_const_shift {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] (g : G → ℝ) (c : ℝ) :
    centered (fun i => g i + c) = centered g := by
  funext i
  simp only [centered, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
  ring

theorem u2Sum_eq_multDeriv {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    u2Sum f = ∑ x : G, ∑ h1 : G, ∑ h2 : G, multDeriv h2 (multDeriv h1 f) x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun h1 _ => ?_
  refine Finset.sum_congr rfl fun h2 _ => ?_
  simp only [multDeriv]
  have hcomm : x + h2 + h1 = x + h1 + h2 := by abel
  rw [hcomm]
  ring

theorem u2Sum_eq_addEnergy4 {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    u2Sum f = addEnergy4 f := by
  classical
  have hred : addEnergy4 f = ∑ a : G, ∑ b : G, ∑ c : G, f a * f b * f c * f (a + b - c) := by
    simp only [addEnergy4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hiff : ∀ d : G, a + b = c + d ↔ d = a + b - c := fun d => by
      constructor
      · intro h
        rw [h]
        abel
      · intro h
        rw [h]
        abel
    simp_rw [hiff]
    simp [Finset.sum_ite_eq']
  rw [hred]
  simp only [u2Sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (G × G) × G ≃ (G × G) × G :=
    { toFun := fun t => ((t.1.1, t.1.1 + t.1.2 + t.2), t.1.1 + t.1.2)
      invFun := fun s => ((s.1.1, s.2 - s.1.1), s.1.2 - s.2)
      left_inv := fun ⟨⟨x, h1⟩, h2⟩ => by
        ext <;> dsimp <;> abel
      right_inv := fun ⟨⟨a, b⟩, c⟩ => by
        ext <;> dsimp <;> abel }
  refine Fintype.sum_equiv e _ _ fun ⟨⟨x, h1⟩, h2⟩ => ?_
  dsimp [e]
  have hd : x + (x + h1 + h2) - (x + h1) = x + h2 := by abel
  rw [hd]
  ring

theorem gowers_u2_u3_u4_invariant_const_shift {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] (g_wm g_true : G → ℝ) (hshift : ∀ i, g_wm i = g_true i - 1) :
    u2Sum (centered g_wm) = u2Sum (centered g_true) ∧
    u3Sum (centered g_wm) = u3Sum (centered g_true) ∧
    u4Sum (centered g_wm) = u4Sum (centered g_true) ∧
    addEnergy4 (centered g_wm) = addEnergy4 (centered g_true) := by
  have heq : g_wm = fun i => g_true i + (-1) := by
    funext i
    rw [hshift i]
    ring
  have hc : centered g_wm = centered g_true := by
    rw [heq]
    exact centered_invariant_const_shift g_true (-1)
  rw [hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem gowers_u2_u3_u4_neg_invariant {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    u2Sum (fun i => -f i) = u2Sum f ∧
    u3Sum (fun i => -f i) = u3Sum f ∧
    u4Sum (fun i => -f i) = u4Sum f ∧
    addEnergy4 (fun i => -f i) = addEnergy4 f := by
  have hderiv : ∀ h : G, multDeriv h (fun i => -f i) = multDeriv h f := by
    intro h
    funext x
    simp [multDeriv]
  have hu2 : u2Sum (fun i => -f i) = u2Sum f := by
    simp only [u2Sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h1 _ =>
      Finset.sum_congr rfl fun h2 _ => by ring
  have hu3 : u3Sum (fun i => -f i) = u3Sum f := by
    simp only [u3Sum, hderiv]
  have hu4 : u4Sum (fun i => -f i) = u4Sum f := by
    simp only [u4Sum, hderiv]
  have he4 : addEnergy4 (fun i => -f i) = addEnergy4 f := by
    rw [← u2Sum_eq_addEnergy4, ← u2Sum_eq_addEnergy4, hu2]
  exact ⟨hu2, hu3, hu4, he4⟩

theorem quad_phase_shift_identity (I : Finset ℕ) (g_wm g_true Φ : ℕ → ℂ)
    (hshift : ∀ i ∈ I, g_wm i = g_true i - 1) :
    ∑ i ∈ I, g_wm i * Φ i = (∑ i ∈ I, g_true i * Φ i) - ∑ i ∈ I, Φ i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hshift i hi]
  ring

/-! ## Section 3: Axis 3 — Universal `p`-adic Carry Markov Matrix (`Theorem 3.1`) -/

def carryMat (p x : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(x + 1) / p, x / p;
     (p - 1 - x) / p, (p - x) / p]

theorem carryMat_col_stochastic {p x : ℚ} (hp : p ≠ 0) (j : Fin 2) :
    ∑ i : Fin 2, carryMat p x i j = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two, carryMat] <;> field_simp [hp] <;> ring

theorem carryMat_nonneg {p x : ℚ} (hp : 0 < p) (hx0 : 0 ≤ x) (hxp : x ≤ p - 1)
    (i j : Fin 2) : 0 ≤ carryMat p x i j := by
  fin_cases i <;> fin_cases j <;> simp [carryMat] <;> exact div_nonneg (by linarith) hp.le

theorem carryMat_det {p x : ℚ} (hp : p ≠ 0) :
    Matrix.det (carryMat p x) = 1 / p := by
  rw [Matrix.det_fin_two]
  simp [carryMat]
  field_simp [hp]
  ring

theorem carryMat_eigenvector {p x : ℚ} (hp : p ≠ 0) :
    Matrix.mulVec (carryMat p x) ![1, -1] = (1 / p) • ![1, -1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, carryMat] <;>
    field_simp [hp] <;> ring

private lemma carryMat_foldl_eigenvector {p : ℚ} (hp : p ≠ 0) :
    ∀ (xs : List ℚ) (M : Matrix (Fin 2) (Fin 2) ℚ) (s : ℚ),
      Matrix.mulVec M ![1, -1] = s • ![1, -1] →
      Matrix.mulVec (xs.foldl (fun acc x => acc * carryMat p x) M) ![1, -1] =
        (s * (1 / p) ^ xs.length) • ![1, -1]
  | [], M, s, hM => by simp [hM]
  | x :: xs, M, s, hM => by
      simp only [List.foldl_cons, List.length_cons]
      have hstep : Matrix.mulVec (M * carryMat p x) ![1, -1] = (s * (1 / p)) • ![1, -1] := by
        rw [← Matrix.mulVec_mulVec, carryMat_eigenvector hp, Matrix.mulVec_smul, hM, smul_smul]
        congr 1
        ring
      simpa [pow_succ', mul_assoc] using carryMat_foldl_eigenvector hp xs (M * carryMat p x)
        (s * (1 / p)) hstep

theorem carryMat_list_decay {p : ℚ} (hp : p ≠ 0) (xs : List ℚ) :
    Matrix.mulVec (xs.foldl (fun acc x => acc * carryMat p x) (1 : Matrix (Fin 2) (Fin 2) ℚ))
      ![1, -1] = ((1 / p) ^ xs.length) • ![1, -1] := by
  simpa using carryMat_foldl_eigenvector hp xs 1 1 (by simp)

theorem carryMat_pow_decay {p x : ℚ} (hp : p ≠ 0) (k : ℕ) :
    Matrix.mulVec ((carryMat p x) ^ k) ![1, -1] = ((1 / p) ^ k) • ![1, -1] := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, carryMat_eigenvector hp, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ']

theorem carryMat_eq_digit_transition {p xk ck c' : ℕ}
    (hp : 2 ≤ p) (hxk : xk < p) (hck : ck < 2) (hc' : c' < 2) :
    (((Finset.range p).filter (fun mk =>
        (mk + (xk + 2 * p - ck - mk) % p + ck) / p = c')).card : ℚ) / (p : ℚ) =
      carryMat (p : ℚ) (xk : ℚ) ⟨c', hc'⟩ ⟨ck, hck⟩ := by
  have hp_pos : 0 < p := by omega
  have hp_qne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hcarry_val : ∀ mk ∈ Finset.range p,
      (mk + (xk + 2 * p - ck - mk) % p + ck) / p =
        if mk + ck ≤ xk then 0 else 1 := by
    intro mk hmk
    have hmk_lt : mk < p := Finset.mem_range.mp hmk
    by_cases hle : mk + ck ≤ xk
    · have hsub : xk + 2 * p - ck - mk = (xk - ck - mk) + p * 2 := by omega
      have hmod : (xk + 2 * p - ck - mk) % p = xk - ck - mk := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsum : mk + (xk - ck - mk) + ck = xk := by omega
      rw [hmod, hsum, ite_eq_left hle, Nat.div_eq_of_lt hxk]
    · have hsub : xk + 2 * p - ck - mk = (p + xk - ck - mk) + p * 1 := by omega
      have hmod : (xk + 2 * p - ck - mk) % p = p + xk - ck - mk := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsum : mk + (p + xk - ck - mk) + ck = xk + p * 1 := by omega
      rw [hmod, hsum, ite_eq_right hle, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hxk]
  have hcard0 : ((Finset.range p).filter (fun mk => mk + ck ≤ xk)).card = xk + 1 - ck := by
    have hset : (Finset.range p).filter (fun mk => mk + ck ≤ xk) = Finset.range (xk + 1 - ck) := by
      ext mk
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.card_range]
  have hcard1 : ((Finset.range p).filter (fun mk => ¬ (mk + ck ≤ xk))).card = p - (xk + 1 - ck) := by
    have hset : (Finset.range p).filter (fun mk => ¬ (mk + ck ≤ xk)) =
        Finset.Ico (xk + 1 - ck) p := by
      ext mk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
  have hck_cases : ck = 0 ∨ ck = 1 := by omega
  have hc'_cases : c' = 0 ∨ c' = 1 := by omega
  rcases hc'_cases with rfl | rfl <;> rcases hck_cases with rfl | rfl
  · have hfilt : (Finset.range p).filter (fun mk =>
        (mk + (xk + 2 * p - 0 - mk) % p + 0) / p = 0) =
        (Finset.range p).filter (fun mk => mk + 0 ≤ xk) := by
      ext mk
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, he⟩
        exact ⟨hm, by rw [hcarry_val mk hm] at he; split_ifs at he with h; omega⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, by rw [hcarry_val mk hm, ite_eq_left h]⟩
    rw [hfilt, hcard0]
    simp [carryMat]
  · have hfilt : (Finset.range p).filter (fun mk =>
        (mk + (xk + 2 * p - 1 - mk) % p + 1) / p = 0) =
        (Finset.range p).filter (fun mk => mk + 1 ≤ xk) := by
      ext mk
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, he⟩
        exact ⟨hm, by rw [hcarry_val mk hm] at he; split_ifs at he with h; omega⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, by rw [hcarry_val mk hm, ite_eq_left h]⟩
    rw [hfilt, hcard0]
    simp [carryMat]
  · have hfilt : (Finset.range p).filter (fun mk =>
        (mk + (xk + 2 * p - 0 - mk) % p + 0) / p = 1) =
        (Finset.range p).filter (fun mk => ¬ (mk + 0 ≤ xk)) := by
      ext mk
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, he⟩
        exact ⟨hm, by rw [hcarry_val mk hm] at he; split_ifs at he with h; omega⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, by rw [hcarry_val mk hm, ite_eq_right h]⟩
    rw [hfilt, hcard1]
    have hcast : ((p - (xk + 1 - 0) : ℕ) : ℚ) = (p : ℚ) - 1 - (xk : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    simp [carryMat]
  · have hfilt : (Finset.range p).filter (fun mk =>
        (mk + (xk + 2 * p - 1 - mk) % p + 1) / p = 1) =
        (Finset.range p).filter (fun mk => ¬ (mk + 1 ≤ xk)) := by
      ext mk
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, he⟩
        exact ⟨hm, by rw [hcarry_val mk hm] at he; split_ifs at he with h; omega⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, by rw [hcarry_val mk hm, ite_eq_right h]⟩
    rw [hfilt, hcard1]
    have hcast : ((p - (xk + 1 - 1) : ℕ) : ℚ) = (p : ℚ) - (xk : ℚ) := by
      have heq : xk + 1 - 1 = xk := by omega
      rw [heq, Nat.cast_sub (by omega)]
    rw [hcast]
    simp [carryMat]

theorem binary_const_carry_vs_gf2_xor :
    (∀ b : Bool, (b.toNat + (!b).toNat + 1) / 2 = 1) ∧
    (∀ b : Bool, (b != !b) = true) ∧
    ((1 + 1) / 2 = 1 ∧ Nat.xor 1 1 = 0) := by
  refine ⟨fun b => by cases b <;> rfl, fun b => by cases b <;> rfl, ?_⟩
  decide

/-! ## Section 4: WZS Lemma 5.1 & 6-Mark Chen Rational Bridge -/

def wzsW (r d s t : ℕ) : ℤ :=
  6 + (if r = 0 then 1 else 0) - 2 * (t : ℤ) - (d : ℤ) - (s : ℤ)
    + (r : ℤ) * ((d : ℤ) + (s : ℤ) - (r : ℤ) - 1)
    + ((Nat.choose (d - r) 2 : ℕ) : ℤ)

def wzsE (ω : ℕ) (w : ℤ) : ℤ :=
  if 3 ≤ ω then max w 0 else 0

theorem wzs_lemma_5_1_pointwise (r d s t ω : ℕ)
    (hrd : r ≤ d) (hds : d ≤ s) (hst : s ≤ t) (htω : t ≤ ω) :
    wzsW r d s t - wzsE ω (wzsW r d s t) ≤ 7 * (if ω ≤ 2 then 1 else 0) := by
  by_cases hω : 3 ≤ ω
  · have hnot : ¬ (ω ≤ 2) := by omega
    simp only [wzsE, ite_eq_left hω, ite_eq_right hnot, mul_zero]
    have hle : wzsW r d s t ≤ max (wzsW r d s t) 0 := le_max_left _ _
    linarith
  · have hle2 : ω ≤ 2 := by omega
    simp only [wzsE, ite_eq_right hω, sub_zero, ite_eq_left hle2, mul_one]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hr with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | omega | decide

theorem wzs_lemma_5_1_sharp :
    wzsW 0 0 0 0 - wzsE 1 (wzsW 0 0 0 0) = 7 ∧
    wzsW 0 0 0 0 - wzsE 2 (wzsW 0 0 0 0) = 7 := by
  decide

private lemma cardFactors_eq_primeFactors_card_sqf :
    ∀ {m : ℕ}, Squarefree m → ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm0 : m ≠ 0 := hm.ne_zero
    by_cases h1 : m = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : k ≠ 0 := fun h => hm0 (by simp [h])
      have hpk_ndvd : ¬ p ∣ k := fun hpk => hp.not_isUnit (hm p (mul_dvd_mul_left p hpk))
      have hk_sqf : Squarefree k := hm.squarefree_of_dvd (dvd_mul_left k p)
      have hk_lt : k < p * k := by
        have hp2 : 2 ≤ p := hp.two_le
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        nlinarith
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hk0,
        ArithmeticFunction.cardFactors_apply_prime hp,
        Nat.primeFactors_mul hp.ne_zero hk0,
        Finset.card_union_of_disjoint (by
          rw [hp.primeFactors, Finset.disjoint_singleton_left]
          intro hmem
          exact hpk_ndvd (Nat.dvd_of_mem_primeFactors hmem)),
        hp.primeFactors, Finset.card_singleton, ih k hk_lt hk_sqf]

theorem wzs_lemma_5_1_of_primeFactors {m : ℕ} (hm : Squarefree m)
    (Pβ Pd0 Pσ Pτ : ℕ → Prop)
    [DecidablePred Pβ] [DecidablePred Pd0] [DecidablePred Pσ] [DecidablePred Pτ]
    (hβd : ∀ p, Pβ p → Pd0 p) (hdσ : ∀ p, Pd0 p → Pσ p) (hστ : ∀ p, Pσ p → Pτ p) :
    let r := (m.primeFactors.filter Pβ).card
    let d := (m.primeFactors.filter Pd0).card
    let s := (m.primeFactors.filter Pσ).card
    let t := (m.primeFactors.filter Pτ).card
    let ω := ArithmeticFunction.cardFactors m
    wzsW r d s t - wzsE ω (wzsW r d s t) ≤ 7 * (if ω ≤ 2 then 1 else 0) := by
  dsimp only
  have hsub1 : m.primeFactors.filter Pβ ⊆ m.primeFactors.filter Pd0 :=
    fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hβd p (Finset.mem_filter.mp hp).2⟩
  have hsub2 : m.primeFactors.filter Pd0 ⊆ m.primeFactors.filter Pσ :=
    fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hdσ p (Finset.mem_filter.mp hp).2⟩
  have hsub3 : m.primeFactors.filter Pσ ⊆ m.primeFactors.filter Pτ :=
    fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hστ p (Finset.mem_filter.mp hp).2⟩
  refine wzs_lemma_5_1_pointwise _ _ _ _ _
    (Finset.card_le_card hsub1) (Finset.card_le_card hsub2) (Finset.card_le_card hsub3) ?_
  rw [cardFactors_eq_primeFactors_card_sqf hm]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem buchstab_six_mark_telescoping_algebra
    {S S0 S1 S2 S3k S3e S3h S4k S4e S4h S5k S5eu S5em S5es S5hu S5hm S5hs
     S6u S6m S6s
     S0U S1L S2U S3kL S3hL S4kU S4hU S5kL S5huL S5hmL S5hsL S6uU S6mU S6sU
     S4dU S4edU S5dL S5eudL S5emdL S5esdL S6udU S6mdU S6sdU
     Ustar G4 G5 G6up G6mid G6same : ℝ}
    (ht03 : S = S0 - S1 + S2 - (S3k + S3e))
    (ht4 : S3e = S3h - (S4k + S4e))
    (ht5 : S4e = S4h - (S5k + S5eu + S5em + S5es))
    (ht6u : S5eu = S5hu - S6u)
    (ht6m : S5em = S5hm - S6m)
    (ht6s : S5es = S5hs - S6s)
    (h0 : S0 ≤ S0U) (h1 : S1L ≤ S1) (h2 : S2 ≤ S2U)
    (h3k : S3kL ≤ S3k) (h3h : S3hL ≤ S3h)
    (h4k : S4k ≤ S4kU) (h4h : S4h ≤ S4hU)
    (h5k : S5kL ≤ S5k) (h5hu : S5huL ≤ S5hu) (h5hm : S5hmL ≤ S5hm) (h5hs : S5hsL ≤ S5hs)
    (h6u : S6u ≤ S6uU) (h6m : S6m ≤ S6mU) (h6s : S6s ≤ S6sU)
    (hU : S0U - S1L + S2U - S3kL - S3hL + S4dU ≤ Ustar)
    (hG4 : S4kU + S4edU ≤ S4dU - G4)
    (hr4 : S4edU = S4hU - S5dL)
    (hG5 : S5dL + G5 ≤ S5kL + S5eudL + S5emdL + S5esdL)
    (hr5u : S5eudL = S5huL - S6udU)
    (hr5m : S5emdL = S5hmL - S6mdU)
    (hr5s : S5esdL = S5hsL - S6sdU)
    (hG6u : S6uU ≤ S6udU - G6up)
    (hG6m : S6mU ≤ S6mdU - G6mid)
    (hG6s : S6sU ≤ S6sdU - G6same) :
    S ≤ Ustar - G4 - G5 - (G6up + G6mid + G6same) := by
  linarith

theorem log_inv_b_cert_lt :
    Real.log ((1 : ℝ) / ((744006 : ℝ) / 1000000)) < 295707 / 1000000 := by
  have hpos : (0 : ℝ) < (1 : ℝ) / ((744006 : ℝ) / 1000000) := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have htaylor : ∑ i ∈ Finset.range 6,
      ((295707 : ℝ) / 1000000) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp ((295707 : ℝ) / 1000000) :=
    Real.sum_le_exp_of_nonneg (by positivity) 6
  have hrat : (1 : ℝ) / ((744006 : ℝ) / 1000000) <
      ∑ i ∈ Finset.range 6, ((295707 : ℝ) / 1000000) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact lt_of_lt_of_le hrat htaylor

theorem chen_milestone_rational_bridge :
    (∀ twoK : ℚ, twoK ≤ 67599793 / 10000000 →
      twoK < 67617368 / 10000000 ∧
      (199897 : ℚ) / 100000 <
        520025515 / 100000000 - twoK * (396966088350619 / 838252800000000)) ∧
    (∀ twoK : ℚ, twoK < 67578133 / 10000000 →
      (2 : ℚ) <
        520025515 / 100000000 - twoK * (396966088350619 / 838252800000000)) ∧
    ((744006 : ℚ) / 1000000 < 745928 / 1000000 ∧
     (745928 : ℚ) / 1000000 < 75 / 100 ∧
     Real.log ((1 : ℝ) / ((744006 : ℝ) / 1000000)) < 295707 / 1000000 ∧
     (0 : ℝ) <
       520025515 / 100000000 -
         (67599793 / 10000000) *
           (396966088350619 / 838252800000000 +
             Real.log ((1 : ℝ) / ((744006 : ℝ) / 1000000)))) := by
  refine ⟨?_, ?_, ?_, ?_, log_inv_b_cert_lt, ?_⟩
  · intro twoK hK
    constructor <;> linarith
  · intro twoK hK
    linarith
  · norm_num
  · norm_num
  · have hlog : Real.log ((1 : ℝ) / ((744006 : ℝ) / 1000000)) < 295707 / 1000000 :=
      log_inv_b_cert_lt
    linarith

private lemma log_inv_b_wzs_ip5_tight :
    Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000)) < 2960075 / 10000000 := by
  have hpos : (0 : ℝ) < (1 : ℝ) / ((743782 : ℝ) / 1000000) := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have htaylor : ∑ i ∈ Finset.range 7,
      ((2960075 : ℝ) / 10000000) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp ((2960075 : ℝ) / 10000000) :=
    Real.sum_le_exp_of_nonneg (by positivity) 7
  have hrat : (1 : ℝ) / ((743782 : ℝ) / 1000000) <
      ∑ i ∈ Finset.range 7, ((2960075 : ℝ) / 10000000) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact lt_of_lt_of_le hrat htaylor

theorem log_inv_b_ip5_lt :
    Real.log ((1 : ℝ) / ((743110 : ℝ) / 1000000)) < 296912 / 1000000 ∧
    Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000)) < 296008 / 1000000 := by
  constructor
  · have hpos : (0 : ℝ) < (1 : ℝ) / ((743110 : ℝ) / 1000000) := by positivity
    rw [Real.log_lt_iff_lt_exp hpos]
    have htaylor : ∑ i ∈ Finset.range 6,
        ((296912 : ℝ) / 1000000) ^ i / (Nat.factorial i : ℝ) ≤
        Real.exp ((296912 : ℝ) / 1000000) :=
      Real.sum_le_exp_of_nonneg (by positivity) 6
    have hrat : (1 : ℝ) / ((743110 : ℝ) / 1000000) <
        ∑ i ∈ Finset.range 6, ((296912 : ℝ) / 1000000) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le hrat htaylor
  · exact lt_trans log_inv_b_wzs_ip5_tight (by norm_num)

/-- Historical endpoint calculation. The revised SV-70 upper bound 6.75734042
does not imply `hK` here, and 0.473468914617 is too small for the revised J.
Use `SV70.chen_2H_outward` in the main package with the revised inputs. -/
theorem chen_2H_ip5_certified_bridge (twoK : ℝ) (hK : twoK ≤ (67573404 : ℝ) / 10000000) :
    let L_wzs : ℝ := (520025515 : ℝ) / 100000000
    let J_wzs : ℝ := (396966088350619 : ℝ) / 838252800000000
    let L_cert : ℝ := (520572726 : ℝ) / 100000000
    let J_cert : ℝ := (473468914617 : ℝ) / 1000000000000
    (L_wzs - twoK * J_wzs > (200022 : ℝ) / 100000 ∧
     (2 : ℝ) < L_wzs - twoK * J_wzs ∧
     L_wzs - twoK * (J_wzs + Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000))) > 0) ∧
    (L_cert - twoK * J_cert > (200633 : ℝ) / 100000 ∧
     (2 : ℝ) < L_cert - twoK * J_cert ∧
     L_cert - twoK * (J_cert + Real.log ((1 : ℝ) / ((743110 : ℝ) / 1000000))) > 0) := by
  dsimp only
  have hlog_wzs_lt : Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000)) < 2960075 / 10000000 :=
    log_inv_b_wzs_ip5_tight
  have hlog_cert_lt : Real.log ((1 : ℝ) / ((743110 : ℝ) / 1000000)) < 296912 / 1000000 :=
    log_inv_b_ip5_lt.1
  have hlog_wzs_pos : 0 < Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000)) :=
    Real.log_pos (by norm_num)
  have hlog_cert_pos : 0 < Real.log ((1 : ℝ) / ((743110 : ℝ) / 1000000)) :=
    Real.log_pos (by norm_num)
  have h1a : ((520025515 : ℝ) / 100000000) - twoK * ((396966088350619 : ℝ) / 838252800000000) >
      (200022 : ℝ) / 100000 := by linarith
  have h1b : (2 : ℝ) <
      ((520025515 : ℝ) / 100000000) - twoK * ((396966088350619 : ℝ) / 838252800000000) := by linarith
  have h1c : ((520025515 : ℝ) / 100000000) -
      twoK * ((396966088350619 : ℝ) / 838252800000000 +
        Real.log ((1 : ℝ) / ((743782 : ℝ) / 1000000))) > 0 := by
    nlinarith
  have h2a : ((520572726 : ℝ) / 100000000) - twoK * ((473468914617 : ℝ) / 1000000000000) >
      (200633 : ℝ) / 100000 := by linarith
  have h2b : (2 : ℝ) <
      ((520572726 : ℝ) / 100000000) - twoK * ((473468914617 : ℝ) / 1000000000000) := by linarith
  have h2c : ((520572726 : ℝ) / 100000000) -
      twoK * ((473468914617 : ℝ) / 1000000000000 +
        Real.log ((1 : ℝ) / ((743110 : ℝ) / 1000000))) > 0 := by
    nlinarith
  exact ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩

end NapIntegerParity
